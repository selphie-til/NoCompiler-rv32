//! The RV32 (ESP32-C61, RV32IMC, ILP32) safety checker for one function of an ELF32 image.
//!
//! The instructions are read straight from the ELF (`nocompiler_rv::rv32_elf::function`, the
//! same parcels the Lean `NoCompiler.RV32.Code` holds); the annotations are a per-function
//! `.ann` file in the format of `safe annotate` (`ann.rs`); the checker (`check.rs`) is the Rust
//! twin of `lean/NoCompiler/RV32/Check.lean`; `infer.rs` makes the record the checker decides;
//! `lean.rs` writes that record as a Lean module, which the Lean checker decides again
//! (`tests/rv32_lean.rs`) and, when accepted, turns into `Meets` with `Fn.check_sound`.
//!
//! `checked` here means this crate's checker accepts; it is not a proof. The proof is the Lean
//! module (`--export-lean`), and `safe prove` for riscv32 (`nocompiler-rel`'s `kernel/rv32.rs`)
//! has the kernel check it and audits the axioms; only that is `proved`.

pub mod ann;
pub mod check;
pub mod cli;
pub mod infer;
pub mod lean;
pub mod witness;

use nocompiler_rv::rv32_elf::Code;

/// The result of checking a function.
pub struct Checked {
    pub code: Code,
    /// The record that was decided (its `queries` count the entailments asked).
    pub record: check::Fn,
    pub outcome: check::Outcome,
}

/// Why no verdict was reached: the input is not usable (bad ELF, no such function, a `.ann` that
/// does not make a record). The rejections are in the `Checked` of the `Ok` case.
#[derive(Debug)]
pub enum Failure {
    /// The ELF or the function cannot be read as RV32 code.
    Elf(String),
    /// The `.ann` file does not parse.
    Ann(ann::AnnError),
    /// The `.ann` file parses but no record can be made from it.
    Record {
        /// The function's address, for the offsets in the rejections.
        entry: u32,
        rejects: Vec<check::Reject>,
    },
}

/// Check the function `name` of the ELF32 image `elf` against the `.ann` text.
pub fn check_function(elf: &[u8], name: &str, ann_text: &str) -> Result<Checked, Failure> {
    let code = nocompiler_rv::rv32_elf::function(elf, name).map_err(Failure::Elf)?;
    check_code(code, name, ann_text)
}

/// Check the function `name` given as parcels (`Code`) against the `.ann` text: what
/// [`check_function`] does after it has read the function out of an ELF. The tests use it for
/// hand-written parcel sequences (`lean/TypedTests/RV32Frame.lean`).
pub fn check_code(code: Code, name: &str, ann_text: &str) -> Result<Checked, Failure> {
    let ann = ann::parse(ann_text, name).map_err(Failure::Ann)?;
    let record = infer::build(&code, name, &ann).map_err(|rejects| Failure::Record {
        entry: code.base,
        rejects,
    })?;
    let outcome = record.check(&code);
    Ok(Checked {
        code,
        record,
        outcome,
    })
}
