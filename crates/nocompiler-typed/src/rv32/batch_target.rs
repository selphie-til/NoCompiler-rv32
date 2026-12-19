//! Propose a closed-set edge from an indirect call's inferred register type.

use super::check::{ROM, Reject};
use super::rom::Rom;
use super::{Failure, ann, bare_name, check_set_rom, stop_table};
use nocompiler_rv::rv32_elf::{function_symbols, stub};

/// Dependencies requested by a supplied annotation. The checker still verifies each edge.
pub fn requested(
    elf: &[u8],
    rom: Option<&Rom>,
    name: &str,
    text: &str,
) -> Result<Vec<u32>, String> {
    ann::parse(text, bare_name(name))
        .map_err(|e| e.msg)?
        .targets
        .values()
        .map(|t| super::targets::address(&t.text, elf, rom))
        .collect()
}

/// Return one caller, its annotation with a `target` added, and the destination address.
/// The caller must resolve the callee at that address and check the resulting closed set again.
pub fn suggest(
    elf: &[u8],
    rom: Option<&Rom>,
    fns: &[(&str, &str)],
) -> Option<(String, String, u32)> {
    let candidate = |name: &str, rejects: &[Reject]| {
        let (name, text) = fns.iter().copied().find(|(n, _)| *n == name)?;
        rejects.iter().find_map(|reject| {
            let (offset, addr) = (reject.offset?, reject.indirect_target?);
            if !callee_entry(elf, rom, addr) {
                return None;
            }
            let updated = insert_target(text, bare_name(name), offset, addr)?;
            Some((name.to_owned(), updated, addr))
        })
    };
    match check_set_rom(elf, rom, fns, &[]) {
        Ok(set) => set
            .members
            .iter()
            .rev()
            .find_map(|m| candidate(&m.record.name, &m.outcome.rejects)),
        Err((name, Failure::Record { rejects, .. })) => candidate(&name, &rejects),
        Err(_) => None,
    }
}

fn callee_entry(elf: &[u8], rom: Option<&Rom>, addr: u32) -> bool {
    let is_function = |bytes: &[u8], addr| {
        function_symbols(bytes).is_ok_and(|syms| {
            syms.iter()
                .any(|&(entry, size, _)| entry == addr && size != 0)
        })
    };
    if is_function(elf, addr) {
        return stop_table(elf).is_ok_and(|stops| stops.iter().all(|&(a, _)| a != addr));
    }
    let Some(rom) = rom.filter(|_| ROM.contains(&addr)) else {
        return false;
    };
    let resets = rom.noreturn();
    if resets.contains(&addr) {
        return false;
    }
    match stub(&rom.bytes, addr) {
        Ok(s) => !resets.contains(&s.target) && is_function(&rom.bytes, s.target),
        Err(_) => is_function(&rom.bytes, addr),
    }
}

fn insert_target(text: &str, name: &str, offset: u32, addr: u32) -> Option<String> {
    let ann = ann::parse(text, name).ok()?;
    if ann.targets.contains_key(&offset) {
        return None;
    }
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut updated = text.to_owned();
    if let Some(block) = ann.blocks.iter().find(|b| b.offset == offset) {
        let at = text
            .split_inclusive('\n')
            .take(block.line)
            .map(str::len)
            .sum();
        let separator = if text[..at].ends_with('\n') {
            ""
        } else {
            newline
        };
        updated.insert_str(at, &format!("{separator}#: target {addr:#010x}{newline}"));
    } else {
        if !updated.ends_with('\n') {
            updated.push_str(newline);
        }
        updated.push_str(&format!(
            "[at .L{name}_{offset:x}]{newline}#: target {addr:#010x}{newline}"
        ));
    }
    Some(updated)
}
