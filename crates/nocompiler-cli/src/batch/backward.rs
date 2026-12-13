//! Propagate concrete requirements at calls rejected by the RV32 checker.

use super::{Contracts, Input};
use nocompiler_rv::rv32::Instr;
use nocompiler_typed::{
    lin::Lin,
    rv32::{
        self,
        check::{self, Rule, SP},
    },
    sig::{CapKind, SigCap},
    syntax::Mode,
};

pub(super) fn suggest(input: &Input<'_>, name: &str, selected: &Contracts) -> Option<String> {
    let text = selected.get(name)?;
    let refs: Vec<_> = selected
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect();
    let set = rv32::check_set_rom(input.elf, input.rom, &refs, &[]).ok()?;
    let caller = set.members.iter().find(|m| m.record.name == name)?;
    let reject = caller.outcome.rejects.first()?;
    if reject.rule != Rule::Call {
        return None;
    }
    let point = usize::try_from(reject.offset? / 2).ok()?;
    let record = &caller.record;
    let state = record.ty_at(point)?;
    let (link, target) = match check::fetch(&caller.code, point)?.instr {
        Instr::Jal(rd, off) => (rd.0, record.pc_of(point).wrapping_add(off.signed() as u32)),
        Instr::Jalr(rd, rs, off) => {
            let addr = state.reg(rs.0)?;
            if !addr.terms.is_empty() {
                return None;
            }
            (
                rd.0,
                (addr.konst as u32).wrapping_add(off.signed() as u32) & !1,
            )
        }
        _ => return None,
    };
    let callee = record.callees.iter().find(|c| c.entry == target)?;
    let stack_rejected = if link == 0 {
        reject.msg.contains("more than this function's `stack ")
    } else {
        reject.msg.starts_with("the callee's stack (")
    };
    if stack_rejected {
        let depth = if link == 0 {
            0
        } else {
            let (_, entry_sp) = record.reg_var.iter().find(|(reg, _)| *reg == SP)?;
            let sp = state.reg(SP)?;
            if sp.terms != Lin::var(*entry_sp).terms || sp.konst > 0 || sp.konst % 16 != 0 {
                return None;
            }
            sp.konst.checked_neg()?
        };
        let stack = depth.checked_add(callee.sig.stack)?;
        if stack > record.sig.stack && stack < 1 << 32 {
            return raise_stack(text, record.sig.stack, stack);
        }
    }
    if !reject
        .msg
        .contains("touches a global variable this function does not lend")
        || name.starts_with("rom:") != callee.name.starts_with("rom:")
    {
        return None;
    }
    let member = set.members.iter().find(|m| m.record.name == callee.name)?;
    for (symbol, addr, size) in &member.global_names {
        let addr = i128::from(*addr);
        let end = addr + i128::from(*size);
        if !reject
            .msg
            .contains(&format!("bytes [{addr:#010x}, {end:#010x})"))
        {
            continue;
        }
        let (_, _, mode) = callee
            .sig
            .borrow
            .iter()
            .filter_map(global)
            .find(|&(from, to, _)| from == addr && to == end)?;
        let covered = record
            .sig
            .borrow
            .iter()
            .filter_map(global)
            .any(|(from, to, held)| {
                from <= addr && end <= to && (held == Mode::Rw || mode == Mode::Ro)
            });
        if !covered {
            let mode = if mode == Mode::Rw { "rw" } else { "ro" };
            return add_global(text, symbol, mode);
        }
    }
    None
}

fn global(cap: &SigCap) -> Option<(i128, i128, Mode)> {
    if !check::is_global(cap) {
        return None;
    }
    let CapKind::Bytes {
        base, len, mode, ..
    } = &cap.kind
    else {
        return None;
    };
    Some((base.konst, base.konst + len.konst, *mode))
}

fn header_lines(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut offset = 0;
    text.split_inclusive('\n')
        .take_while(|line| !line.trim_start().starts_with("[at"))
        .map(move |line| {
            let start = offset;
            offset += line.len();
            (start, line)
        })
}

fn raise_stack(text: &str, old: i128, new: i128) -> Option<String> {
    for (start, line) in header_lines(text) {
        let Some(annot) = line.trim_start().strip_prefix("#:") else {
            continue;
        };
        let mut words = annot.split_whitespace();
        while let Some(word) = words.next() {
            if word == "stack" {
                let bytes = words.next()?;
                if bytes.parse::<i128>().ok()? != old {
                    return None;
                }
                let at = start + (bytes.as_ptr() as usize - line.as_ptr() as usize);
                let mut updated = text.to_owned();
                updated.replace_range(at..at + bytes.len(), &new.to_string());
                return Some(updated);
            }
        }
    }
    None
}

fn add_global(text: &str, symbol: &str, mode: &str) -> Option<String> {
    let mut end = 0;
    for (start, line) in header_lines(text) {
        end = start + line.len();
        let Some(annot) = line.trim_start().strip_prefix("#:") else {
            continue;
        };
        let mut words = annot.split_whitespace();
        while let Some(word) = words.next() {
            if word == "global" && words.next() == Some(symbol) {
                let old = words.next()?;
                if old != "ro" || mode != "rw" {
                    return None;
                }
                let at = start + (old.as_ptr() as usize - line.as_ptr() as usize);
                let mut updated = text.to_owned();
                updated.replace_range(at..at + old.len(), mode);
                return Some(updated);
            }
        }
    }
    let separator = if text[..end].ends_with('\n') {
        ""
    } else {
        "\n"
    };
    Some(format!(
        "{}{separator}#:   global {symbol} {mode}\n{}",
        &text[..end],
        &text[end..]
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stack_edit_preserves_the_contract_and_blocks() {
        let original =
            "#: fn caller [p] in a0: int(p) stack 16\n[at .Lcaller_4]\n#: target callee\n";
        let proposed = raise_stack(original, 16, 48).unwrap();
        assert_eq!(proposed, original.replacen("stack 16", "stack 48", 1));
        assert!(raise_stack(original, 32, 48).is_none());
    }

    #[test]
    fn global_edit_merges_permissions_and_preserves_targets() {
        let original = "#: fn caller [] stack 0\n[at .Lcaller_4]\n#: target callee\n";
        let ro = add_global(original, "ticks", "ro").unwrap();
        assert_eq!(
            ro,
            "#: fn caller [] stack 0\n#:   global ticks ro\n[at .Lcaller_4]\n#: target callee\n"
        );
        let rw = add_global(&ro, "ticks", "rw").unwrap();
        assert_eq!(rw, ro.replacen("ticks ro", "ticks rw", 1));
        assert!(add_global(&rw, "ticks", "ro").is_none());
    }

    #[test]
    fn fills_missing_global_and_stack_at_a_firmware_call() {
        use clap::Parser;

        #[derive(Parser)]
        struct Cli {
            #[command(flatten)]
            args: super::super::Args,
        }

        let elf = include_bytes!("../../../../tests/rv32/fixtures/esp32c61.elf");
        let cli = Cli::parse_from(["batch", "fixture.elf", "--infer"]);
        let input = Input {
            catalog: Default::default(),
            args: &cli.args,
            elf,
            rom: None,
            nodes: Vec::new(),
            repairs: Contracts::new(),
        };
        let caller = "realtime_getres";
        let callee = "esp_system_get_time_resolution";
        let caller_text = include_str!("../../../../tests/rv32/fixtures/realtime_getres.ann");
        let callee_text =
            include_str!("../../../../tests/rv32/fixtures/esp_system_get_time_resolution.ann");
        let mut selected = Contracts::from([
            (caller.into(), caller_text.into()),
            (
                callee.into(),
                callee_text.replace("stack  0", "stack  32")
                    + "#:   global uxSchedulerSuspended rw\n",
            ),
        ]);
        let with_global = suggest(&input, caller, &selected).unwrap();
        assert!(with_global.contains("global uxSchedulerSuspended rw"));
        selected.insert(caller.into(), with_global);
        let with_stack = suggest(&input, caller, &selected).unwrap();
        assert!(with_stack.contains("stack  48"));
        selected.insert(caller.into(), with_stack);
        let refs: Vec<_> = selected
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str()))
            .collect();
        let set = rv32::check_set(elf, &refs).unwrap();
        assert!(set.members.iter().all(|m| m.outcome.accepted()));
        assert!(suggest(&input, caller, &selected).is_none());
    }
}
