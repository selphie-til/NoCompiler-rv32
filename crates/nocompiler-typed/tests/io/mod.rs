//! Hand-written programs that read the peripheral window (unit U14b), with the `.ann` text of each.
//! Shared by `rv32_check.rs` and `rv32_lean.rs`. The parcels are the output of `llvm-mc
//! -triple=riscv32 -mattr=+m,+c -filetype=obj` (and `llvm-objdump -d`) for the assembler text in the
//! comment of each.
//!
//! A `lw` whose address the checker shows to be a 4-aligned word of `[0x60000000, 0x600D0000)` is
//! accepted, and its destination is a fresh unknown word every time. The refused programs and
//! variants each miss one condition: the width, the lower or upper bound, the alignment, or they
//! use the value read as a pointer or claim something of it.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The accepted programs, in the order they are listed in the test files.
pub const NAMES: &[&str] = &["io_guard", "io_twice", "io_last", "io_param"];

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // lui a5, 0x600c2; lw a0, 64(a5); ret  (the bytes of esp_hw_stack_guard_get_pc)
        "io_guard" => &[0x27b7, 0x600c, 0x43a8, 0x8082],
        // lui a5, 0x600b5; addi a5, a5, -2048; lw a1, 76(a5); lw a0, 76(a5); sub a0, a0, a1; ret
        "io_twice" => &[
            0x57b7, 0x600b, 0x8793, 0x8007, 0x47ec, 0x47e8, 0x8d0d, 0x8082,
        ],
        // lui a5, 0x600d0; lw a0, -4(a5); ret  (0x600cfffc, the last word of the window)
        "io_last" => &[0x07b7, 0x600d, 0xa503, 0xffc7, 0x8082],
        // lw a0, 0(a0); ret
        "io_param" => &[0x4108, 0x8082],
        // lui a5, 0x600b5; addi a5, a5, -2048; lw a0, 76(a5); lw a0, 0(a0); ret
        "io_deref" => &[0x57b7, 0x600b, 0x8793, 0x8007, 0x47e8, 0x4108, 0x8082],
        // lui a5, 0x600d0; lw a0, -2(a5); ret  (0x600cfffe: two bytes past the end)
        "io_straddle" => &[0x07b7, 0x600d, 0xa503, 0xffe7, 0x8082],
        // lui a5, 0x600d0; lw a0, 0(a5); ret  (0x600d0000, the end of the window)
        "io_past" => &[0x07b7, 0x600d, 0x4388, 0x8082],
        // lui a5, 0x60000; lw a0, -4(a5); ret  (0x5ffffffc, below the window)
        "io_below" => &[0x07b7, 0x6000, 0xa503, 0xffc7, 0x8082],
        // lui a5, 0x600b5; addi a5, a5, -2048; lw a0, 78(a5); ret  (0x600b484e, misaligned)
        "io_misaligned" => &[0x57b7, 0x600b, 0x8793, 0x8007, 0xa503, 0x04e7, 0x8082],
        // lui a5, 0x600b5; addi a5, a5, -2048; lhu a0, 76(a5); ret  (a 2-byte load)
        "io_half" => &[0x57b7, 0x600b, 0x8793, 0x8007, 0xd503, 0x04c7, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The entry constraint of `io_param`: `p` is a 4-aligned word of the window.
pub const PARAM_PRE: &str = "where  1610612736 ≤ p ∧ p + 4 ≤ 1611464704 ∧ 4 ∣ p";

/// The `.ann` text of the function `name`: safety only, `out a0: int`. `io_param` takes the address
/// `p` in a0 under `PARAM_PRE`; the others take nothing.
pub fn ann(name: &str) -> String {
    if name == "io_param" {
        format!(
            "#: fn {name} [p]\n#:   in     a0: int(p)\n#:   {PARAM_PRE}\n#:   out    a0: int\n#:   stack  0\n"
        )
    } else {
        format!("#: fn {name} []\n#:   out    a0: int\n#:   stack  0\n")
    }
}

/// (name, from, to, rule, byte offset): a variant of an accepted program's `.ann` that the checker
/// refuses, by the rule (`Rule::as_str`) at the offset named.
pub const REFUSED: &[(&str, &str, &str, &str, u32)] = &[
    // no mask: nothing bounds the word read
    (
        "io_guard",
        "out    a0: int",
        "out    a0: int(r)\n#:   where  r < 16",
        "ret",
        6,
    ),
    // the two reads are two fresh words: their difference is not known to be 0
    (
        "io_twice",
        "out    a0: int",
        "out    a0: int(0)",
        "ret",
        0xe,
    ),
    // p may be the end of the window
    (
        "io_param",
        "p + 4 ≤ 1611464704",
        "p ≤ 1611464704",
        "load",
        0,
    ),
    // p may be the word below the window
    ("io_param", "1610612736 ≤ p", "1610612732 ≤ p", "load", 0),
    // p may be misaligned
    ("io_param", " ∧ 4 ∣ p", "", "load", 0),
];

/// (name, byte offset): programs refused at a load with their `ann`.
pub const REFUSED_CODE: &[(&str, u32)] = &[
    // the second load's address is the word read: an unknown word, not a pointer
    ("io_deref", 0xa),
    ("io_straddle", 4),
    ("io_past", 4),
    ("io_below", 4),
    ("io_misaligned", 8),
    ("io_half", 8),
];
