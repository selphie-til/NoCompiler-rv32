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

fn invalid(msg: impl std::fmt::Display) -> ExitCode {
    eprintln!("{msg}");
    ExitCode::from(3)
}

fn ident(sym: &str) -> String {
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

pub fn run(req: &Request) -> ExitCode {
    let elf = match std::fs::read(req.file) {
        Ok(b) => b,
        Err(e) => return invalid(format!("{}: {e}", req.file)),
    };
    let ann_text = match std::fs::read_to_string(req.ann) {
        Ok(t) => t,
        Err(e) => return invalid(format!("{}: {e}", req.ann)),
    };
    let started = std::time::Instant::now();
    let checked = match super::check_function(&elf, req.function, &ann_text) {
        Ok(c) => c,
        Err(Failure::Elf(e)) => return invalid(format!("{}: {}: {e}", req.file, req.function)),
        Err(Failure::Ann(e)) => {
            return invalid(format!("{}:{}: [annotation] {}", req.ann, e.line, e.msg));
        }
        Err(Failure::Record { entry, rejects: rs }) => {
            let mut syntax = false;
            for r in &rs {
                match r.line {
                    Some(line) => {
                        syntax = true;
                        let at = r
                            .offset
                            .map(|o| format!(" (at {}+{o:#x})", req.function))
                            .unwrap_or_default();
                        eprintln!("{}:{line}: [{}] {}{at}", req.ann, r.rule.as_str(), r.msg);
                    }
                    None => print_reject(req.function, entry, r),
                }
            }
            return ExitCode::from(if syntax { 3 } else { 1 });
        }
    };
    let micros = started.elapsed().as_micros();
    if let Some(out) = req.export_lean {
        let module = format!("RV32Export.{}", ident(req.function));
        let text = super::lean::module(&checked.record, &checked.code, &checked.outcome, &module);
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
        for r in &checked.outcome.rejects {
            print_reject(req.function, checked.code.base, r);
        }
        ExitCode::from(1)
    }
}
