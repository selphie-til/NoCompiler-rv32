//! Hand-written programs with loops that may not end (unit U23b, docs/rv32/u23-may-loop-design.md),
//! with the `.ann` text of each. The parcels are the output of `llvm-mc -triple=riscv32 -mattr=+c
//! -show-encoding` for the assembler text in the comment of each.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

pub const BASE: u32 = 0x4200_0000;

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // 0: c.beqz a0, 0b; ret  (waits while a0 = 0)
        "wait" => &[0xc101, 0x8082],
        // c.beqz a0, 1f; 0: c.j 0b; 1: ret  (spins for ever when a0 ≠ 0)
        "stuck" => &[0xc111, 0xa001, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`: `partial` (or not), the parameter `p` in a0, the loop
/// head's `inv` without `decreases`, and the extra header lines `extra`.
pub fn ann(name: &str, partial: bool, extra: &str) -> String {
    let head = match name {
        "wait" => 0,
        "stuck" => 2,
        _ => unreachable!(),
    };
    format!(
        "#: {}fn {name} [p]\n#:   in     a0: int(p)\n{extra}#:   stack  0\n\n[at .L{name}_{head:x}]\n#: inv [] a0: int(p)\n",
        if partial { "partial " } else { "" }
    )
}
