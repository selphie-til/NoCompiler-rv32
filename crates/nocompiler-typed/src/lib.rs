//! Typed RISC-V and AArch64 assembly, v0: the checker for safe functions.
//!
//! Without `--prove`, "safe" means "accepted by this crate": the checker is trusted.

pub mod a64;
pub mod asm;
mod certgen;
pub mod cfg;
pub mod check;
pub mod cli;
pub mod export;
pub mod formula;
pub mod indirect;
pub mod isa;
pub mod lean_runtime;
pub mod ledger;
pub mod lin;
pub mod link;
pub mod object;
pub mod presburger;
pub mod prove;
pub mod rv32;
pub mod sig;
pub mod syntax;
pub mod target;
