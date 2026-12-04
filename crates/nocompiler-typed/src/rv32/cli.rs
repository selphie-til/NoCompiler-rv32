//! `nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann [--export-lean OUT.lean]`:
//! check one function of an ELF32 image against its `.ann` file.
//!
//! Output, one line per function, in the shape of the RV64 checker's:
//!
//! ```text
//! nc_sum: checked (24 queries, 1500 µs)
//! nc_sum: REJECTED nc_sum+0x12 (0x42006266): [load] the 4-byte access at ...
//! ```
//!
//! Exit status 0 when accepted, 1 when rejected, 3 on invalid input (an unreadable file, no such
//! function, a `.ann` that does not parse or cannot make a record), 2 on usage.
//! `checked` is this crate's checker; the proof is the module `--export-lean` writes.

use super::{Failure, check};
use std::process::ExitCode;

/// What `safe check` says of a typed assembly text for riscv32 (it has no assembly front end).
pub const TEXT_UNSUPPORTED: &str = "riscv32: typed assembly text is not checked; check one function of an ELF32 image: nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann";

/// What `safe check` says of an RV32 ELF given without the function and its annotations.
pub const NEEDS_FUNCTION: &str = "riscv32: safe check takes one function of an ELF32 image: give --function SYM and --ann FILE.ann";

/// What the command line gave for a riscv32 check.
pub struct Request<'a> {
    pub file: &'a str,
    pub function: &'a str,
    pub ann: &'a str,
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

/// The function of an ELF32 image and its `.ann`, read and checked by the Rust checker; `Err`
/// is the status to exit with (3 for an input that makes no record, 1 for rejections the
/// checker found while building the record; the message is already printed).
pub fn load(file: &str, function: &str, ann: &str) -> Result<super::Checked, ExitCode> {
    let elf = match std::fs::read(file) {
        Ok(b) => b,
        Err(e) => return Err(invalid(format!("{file}: {e}"))),
    };
    let ann_text = match std::fs::read_to_string(ann) {
        Ok(t) => t,
        Err(e) => return Err(invalid(format!("{ann}: {e}"))),
    };
    match super::check_function(&elf, function, &ann_text) {
        Ok(c) => Ok(c),
        Err(Failure::Elf(e)) => Err(invalid(format!("{file}: {function}: {e}"))),
        Err(Failure::Ann(e)) => Err(invalid(format!("{ann}:{}: [annotation] {}", e.line, e.msg))),
        Err(Failure::Record { entry, rejects: rs }) => {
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
                    None => print_reject(function, entry, r),
                }
            }
            Err(ExitCode::from(if syntax { 3 } else { 1 }))
        }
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
    let checked = match load(req.file, req.function, req.ann) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let micros = started.elapsed().as_micros();
    if let Some(out) = req.export_lean {
        let module = format!("RV32Export.{}", ident(req.function));
        let witness = if checked.outcome.accepted() {
            match super::witness::find(&checked.record, &checked.code) {
                Ok(w) => Some(w),
                Err(why) => {
                    eprintln!(
                        "{}: [sig] {why}; the exported module has no pre_sat",
                        req.function
                    );
                    None
                }
            }
        } else {
            None
        };
        let text = super::lean::module(
            &checked.record,
            &checked.code,
            &checked.outcome,
            witness.as_ref(),
            &module,
        );
        if let Err(e) = std::fs::write(out, text) {
            return invalid(format!("{out}: {e}"));
        }
    }
    if checked.outcome.accepted() {
        println!(
            "{}: checked ({} queries, {micros} µs)",
            req.function,
            checked.record.queries.get()
        );
        ExitCode::SUCCESS
    } else {
        print_rejects(req.function, &checked);
        ExitCode::from(1)
    }
}
