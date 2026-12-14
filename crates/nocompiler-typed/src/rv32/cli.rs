//! `nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann [--function ...]
//! [--export-lean OUT.lean]`: check the functions of an ELF32 image (a closed set, when several are
//! given) against their `.ann` files, the nth `--function` with the nth `--ann`.
//!
//! Output, one line per function, in the shape of the RV64 checker's:
//!
//! ```text
//! nc_sum: checked (24 queries, 1500 µs)
//! nc_sum: REJECTED nc_sum+0x12 (0x42006266): [load] the 4-byte access at ...
//! ```
//!
//! (unit U17a) `--rom ROM.elf` gives the ESP32-C61 mask ROM ([`super::rom`]): a name the image has
//! no function of is looked up there, the ROM jump-table entries the functions call join the set
//! (each gets its own line after the functions given), and a set with ROM bytes says `; rom
//! esp32c61_rev100_rom.elf sha256 …`. A file with another sha256 is invalid input (3).
//!
//! A function that reads or writes the peripheral window gets `; peripheral reads EFUSE0` and
//! `; peripheral writes ...` inside the parentheses ([`io_note`]), and one that reads or writes a
//! global variable `; global reads xTickCount` and `; global writes ...` before them
//! ([`globals_note`], unit U15d): reports, not verdicts. (Unit U20b) A function that calls or jumps
//! to a stop (`abort`, `__assert_func`) on a live path gets `; stops NAME@ADDR, ...`
//! ([`stops_note`]): its theorem is `MeetsStop` with them. (Unit U23b) A `partial` function gets
//! `; loops NAME+OFF@ADDR, ...` ([`loops_note`]): the heads of its loops without `decreases`; its
//! theorem is `MeetsP` (no termination).
//!
//! Exit status 0 when accepted, 1 when rejected, 3 on invalid input (an unreadable file, no such
//! function, a `.ann` that does not parse or cannot make a record), 2 on usage.
//! `checked` is this crate's checker; the proof is the module `--export-lean` writes.

use super::{Failure, check};
use std::process::ExitCode;

/// What `safe check` says of a typed assembly text for riscv32 (it has no assembly front end).
pub const TEXT_UNSUPPORTED: &str = "riscv32: typed assembly text is not checked; check one function of an ELF32 image: nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann";

/// What `safe check` says of an RV32 ELF given without the function and its annotations.
pub const NEEDS_FUNCTION: &str = "riscv32: safe check takes functions of an ELF32 image: give --function SYM and --ann FILE.ann (once for each function of the closed set)";

/// What it says when the `--function` and `--ann` options do not pair up.
pub const UNPAIRED: &str = "riscv32: give each --function SYM its own --ann FILE.ann (the nth --function goes with the nth --ann)";

/// What it says of an `--assume` value that is not `SYM=FILE.ann`.
pub const BAD_ASSUME: &str =
    "riscv32: --assume takes SYM=FILE.ann (the callee's name and the .ann file with its signature)";

/// What the command line gave for a riscv32 check.
pub struct Request<'a> {
    pub file: &'a str,
    /// The functions of the closed set and their `.ann` files, paired by position.
    pub functions: &'a [String],
    pub anns: &'a [String],
    /// `SYM=FILE.ann` for each callee whose contract is assumed (U9c).
    pub assumes: &'a [String],
    /// The ROM image (unit U17a, `--rom`).
    pub rom: Option<&'a str>,
    pub export_lean: Option<&'a str>,
}

pub fn invalid(msg: impl std::fmt::Display) -> ExitCode {
    eprintln!("{msg}");
    ExitCode::from(3)
}

pub fn ident(sym: &str) -> String {
    sym.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn print_reject(name: &str, entry: u32, r: &check::Reject) {
    match r.offset {
        Some(off) => println!(
            "{name}: REJECTED {name}+{off:#x} ({:#010x}): [{}] {}",
            entry.wrapping_add(off),
            r.rule.as_str(),
            r.msg
        ),
        None => println!("{name}: REJECTED [{}] {}", r.rule.as_str(), r.msg),
    }
}

/// The functions of an ELF32 image and their `.ann` files, read and checked by the Rust checker
/// as one closed set; `Err` is the status to exit with (3 for an input that makes no record, 1
/// for rejections the checker found while building a record or for a set that cannot be one; the
/// message is already printed).
pub fn load_set(
    file: &str,
    rom: Option<&str>,
    functions: &[String],
    anns: &[String],
    assumes: &[String],
) -> Result<super::SetChecked, ExitCode> {
    if functions.is_empty() || functions.len() != anns.len() {
        return Err(invalid(UNPAIRED));
    }
    let elf = match std::fs::read(file) {
        Ok(b) => b,
        Err(e) => return Err(invalid(format!("{file}: {e}"))),
    };
    let rom = match rom.map(super::rom::Rom::read).transpose() {
        Ok(r) => r,
        Err(e) => return Err(invalid(e)),
    };
    let mut texts = Vec::new();
    for ann in anns {
        match std::fs::read_to_string(ann) {
            Ok(t) => texts.push(t),
            Err(e) => return Err(invalid(format!("{ann}: {e}"))),
        }
    }
    let pairs: Vec<(&str, &str)> = functions
        .iter()
        .map(String::as_str)
        .zip(texts.iter().map(String::as_str))
        .collect();
    let mut assumed_names = Vec::new();
    let mut assumed_files = Vec::new();
    let mut assumed_texts = Vec::new();
    for a in assumes {
        let Some((sym, path)) = a
            .split_once('=')
            .filter(|(s, p)| !s.is_empty() && !p.is_empty())
        else {
            return Err(invalid(BAD_ASSUME));
        };
        match std::fs::read_to_string(path) {
            Ok(t) => assumed_texts.push(t),
            Err(e) => return Err(invalid(format!("{path}: {e}"))),
        }
        assumed_names.push(sym.to_string());
        assumed_files.push(path.to_string());
    }
    let assumed_pairs: Vec<(&str, &str)> = assumed_names
        .iter()
        .map(String::as_str)
        .zip(assumed_texts.iter().map(String::as_str))
        .collect();
    let ann_of = |name: &str| {
        functions
            .iter()
            .position(|f| f == name)
            .map(|i| anns[i].as_str())
            .or_else(|| {
                assumed_names
                    .iter()
                    .position(|f| f == name)
                    .map(|i| assumed_files[i].as_str())
            })
            .unwrap_or("")
    };
    match super::check_set_rom(&elf, rom.as_ref(), &pairs, &assumed_pairs) {
        Ok(c) => Ok(c),
        Err((function, Failure::Elf(e))) => Err(invalid(format!("{file}: {function}: {e}"))),
        Err((function, Failure::Ann(e))) => Err(invalid(format!(
            "{}:{}: [annotation] {}",
            ann_of(&function),
            e.line,
            e.msg
        ))),
        Err((_, Failure::Assume { name, msg })) => {
            println!("{name}: REJECTED [assume] {msg}");
            Err(ExitCode::from(1))
        }
        Err((_, Failure::Set(m))) => {
            println!("REJECTED [set] {m}");
            Err(ExitCode::from(1))
        }
        Err((function, Failure::Record { entry, rejects: rs })) => {
            let ann = ann_of(&function);
            let mut syntax = false;
            for r in &rs {
                match r.line {
                    Some(line) => {
                        syntax = true;
                        let at = r
                            .offset
                            .map(|o| format!(" (at {function}+{o:#x})"))
                            .unwrap_or_default();
                        eprintln!("{ann}:{line}: [{}] {}{at}", r.rule.as_str(), r.msg);
                    }
                    None => print_reject(&function, entry, r),
                }
            }
            Err(ExitCode::from(if syntax { 3 } else { 1 }))
        }
    }
}

/// `; assumes SYM@ADDR: SIG; ...` for the callees the result of the run assumes, or nothing: the
/// theorem of a run is one, under the contracts of all of them.
pub fn assumes_note(assumed: &[super::Assumed]) -> String {
    if assumed.is_empty() {
        return String::new();
    }
    let list: Vec<String> = assumed.iter().map(|a| a.show()).collect();
    format!("; assumes {}", list.join("; "))
}

/// `; rom esp32c61_rev100_rom.elf sha256 …` when some segment of the set's image is the ROM's
/// (unit U17a; the result then rests on ROM-1), or nothing.
pub fn rom_note(set: &super::SetChecked) -> String {
    if set.rom.is_some() {
        format!("; {}", super::rom::note())
    } else {
        String::new()
    }
}

/// `; peripheral reads B, ...; peripheral writes B, ...` for the blocks of the peripheral window a
/// function reads and writes (the parts that are empty are left out), or nothing. It is a report
/// of the Rust checker's view, not part of `checked` or `proved`.
pub fn io_note(b: &check::IoBlocks) -> String {
    let mut out = String::new();
    for (verb, list) in [("reads", &b.reads), ("writes", &b.writes)] {
        if !list.is_empty() {
            out.push_str(&format!("; peripheral {verb} {}", list.join(", ")));
        }
    }
    out
}

/// `; global reads G, ...; global writes G, ...` for the global variables a function reads and
/// writes (the parts that are empty are left out), or nothing. It is a report of the Rust checker's
/// view, not part of `checked` or `proved`.
pub fn globals_note(g: &check::Globals) -> String {
    let mut out = String::new();
    for (verb, list) in [("reads", &g.reads), ("writes", &g.writes)] {
        if !list.is_empty() {
            out.push_str(&format!("; global {verb} {}", list.join(", ")));
        }
    }
    out
}

/// (Unit U20b) `stops NAME@ADDR, ...`: the stops a function calls or jumps to on a live path, as
/// the output of `safe check` and `safe prove` lists them.
pub fn stops_text(stops: &[(u32, String)]) -> String {
    format!(
        "stops {}",
        stops
            .iter()
            .map(|(a, n)| format!("{n}@{a:#010x}"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// (Unit U23b) `loops NAME+OFF@ADDR, ...` for a `partial` function: the heads of its loops without
/// `decreases` (an untrusted record; the theorem does not say that only these may spin), then
/// (unit U23c) `via CALLEE` for each `partial` callee it calls or tail-calls, or `loops none` when
/// it has neither.
pub fn loops_text(f: &check::Fn) -> String {
    let items: Vec<String> = f
        .spins()
        .iter()
        .map(|(off, a)| format!("{}+{off:#x}@{a:#010x}", f.loop_owner()))
        .chain(f.partial_callees().iter().map(|n| format!("via {n}")))
        .collect();
    if items.is_empty() {
        return "loops none".into();
    }
    format!("loops {}", items.join(", "))
}

/// `; loops ...` for a `partial` function (unit U23b), or nothing.
pub fn loops_note(f: &check::Fn) -> String {
    if f.sig.partial {
        format!("; {}", loops_text(f))
    } else {
        String::new()
    }
}

/// `; stops NAME@ADDR, ...` for a function with stops (unit U20b), or nothing.
pub fn stops_note(stops: &[(u32, String)]) -> String {
    if stops.is_empty() {
        String::new()
    } else {
        format!("; {}", stops_text(stops))
    }
}

/// Print the rejections of a checked function, one line each.
pub fn print_rejects(function: &str, checked: &super::Checked) {
    for r in &checked.outcome.rejects {
        print_reject(function, checked.code.base, r);
    }
}

pub fn run(req: &Request) -> ExitCode {
    let started = std::time::Instant::now();
    let set = match load_set(req.file, req.rom, req.functions, req.anns, req.assumes) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let micros = started.elapsed().as_micros();
    if let Some(out) = req.export_lean
        && let Err(code) = export(&set, out)
    {
        return code;
    }
    // the lines come in the order the functions were given, then the ROM jump-table entries
    let mut ok = true;
    for name in req.functions.iter().chain(&set.stubs) {
        let Some(m) = set.members.iter().find(|m| &m.record.name == name) else {
            continue;
        };
        if m.outcome.accepted() {
            println!(
                "{name}: checked ({} queries, {micros} µs{}{}{}{}{}{})",
                m.record.queries.get(),
                loops_note(&m.record),
                stops_note(&m.record.stops),
                assumes_note(&set.assumed),
                rom_note(&set),
                globals_note(&m.globals()),
                io_note(&m.io_blocks())
            );
        } else {
            ok = false;
            print_rejects(name, m);
        }
    }
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// Write the Lean module of the set to `out`: the module of `lean::module` for one function that
/// calls nothing, `lean::set_module` otherwise (all accepted, each with a witness; if not, the
/// module has no `pre_sat` or is not written, and the reason is printed).
fn export(set: &super::SetChecked, out: &str) -> Result<(), ExitCode> {
    let first = &set.members[0];
    let module = format!("RV32Export.{}", ident(&first.record.name));
    let mut witnesses = Vec::new();
    for m in &set.members {
        if !m.outcome.accepted() {
            witnesses.push(None);
            continue;
        }
        match super::witness::find_in(&m.record, &set.image) {
            Ok(w) => witnesses.push(Some(w)),
            Err(why) => {
                eprintln!(
                    "{}: [sig] {why}; the exported module has no pre_sat",
                    m.record.name
                );
                witnesses.push(None);
            }
        }
    }
    let text = if set.members.len() == 1 && set.assumed.is_empty() && set.image.segs.len() == 1 {
        super::lean::module(
            &first.record,
            &first.code,
            &first.outcome,
            witnesses[0].as_ref(),
            &module,
        )
    } else if let Some(parts) = set
        .members
        .iter()
        .zip(&witnesses)
        .map(|(m, w)| {
            w.as_ref().map(|witness| super::lean::Member {
                f: &m.record,
                witness,
            })
        })
        .collect::<Option<Vec<_>>>()
    {
        super::lean::set_module(&parts, &set.assumed, &set.image, &module)
    } else {
        eprintln!(
            "a set module is only written when every function is accepted and has a witness; {out} is not written"
        );
        return Ok(());
    };
    std::fs::write(out, text).map_err(|e| invalid(format!("{out}: {e}")))
}
