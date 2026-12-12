//! Hand-written programs with backward edges (unit U16, docs/rv32/u16-back-tail.md), with the
//! `.ann` text of each. Shared by `rv32_check.rs` and `rv32_lean.rs`. The parcels are the output of
//! `llvm-mc -triple=riscv32 -mattr=+c -show-encoding` for the assembler text in the comment of each.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The programs whose backward edges go into a tail: accepted.
pub const NAMES: &[&str] = &["back_tail", "tail_chain"];

/// The programs with a real loop and no `inv`: refused (`[rank]`).
pub const REFUSED: &[&str] = &["loop_no_inv"];

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // bnez a0, 1f; li a0, 1; 0: ret; 1: li a0, 2; j 0b  (the tail {ret})
        "back_tail" => &[0xe119, 0x4505, 0x8082, 0x4509, 0xbff5],
        // bnez a0, 1f; li a0, 1; 0: ret; 1: beqz a1, 3f; 2: li a0, 2; j 0b; 3: li a0, 3; j 2b
        // (two tails, {ret} and {2b, the j, ret}: the jump to 0b enters the first from the second)
        "tail_chain" => &[
            0xe119, 0x4505, 0x8082, 0xc199, 0x4509, 0xbfed, 0x450d, 0xbfed,
        ],
        // 0: addi a0, a0, -1; bnez a0, 0b; ret  (the backward edge's target reaches it again)
        "loop_no_inv" => &[0x157d, 0xfd7d, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`: parameters `p` (a0) and `q` (a1), `a0` out.
pub fn ann(name: &str) -> String {
    let joins = match name {
        "back_tail" => "\n[at .Lback_tail_4]\n#: join a0: int\n",
        "tail_chain" => "\n[at .Ltail_chain_4]\n#: join a0: int\n\n[at .Ltail_chain_8]\n#: join\n",
        _ => "",
    };
    format!(
        "#: fn {name} [p, q]\n#:   in     a0: int(p), a1: int(q)\n#:   out    a0: int\n#:   stack  0\n{joins}"
    )
}
