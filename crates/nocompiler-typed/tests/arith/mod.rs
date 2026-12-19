//! The hand-written programs of `lean/TypedTests/RV32Arith.lean` (unit U10, the arithmetic rules),
//! with the `.ann` text of each: the same code the Lean file decides with hand-written records and
//! the Lean module of `rv32_lean.rs` decides with the records `infer` makes. Shared by
//! `rv32_check.rs` and `rv32_lean.rs`. The parcels are the output of `llvm-mc -triple=riscv32
//! -mattr=+m,+c` for the assembler text in the comment of each.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The programs, in the order they are listed in the test files.
pub const NAMES: &[&str] = &[
    "folded_high",
    "lui_const",
    "sub_neg",
    "neg",
    "not_",
    "andi_low",
    "andi_high",
    "mask_load",
    "and_ff",
    "cmp",
    "cmpu",
    "slti_",
    "srli_",
    "srl_c",
    "sll_c",
    "mul_c",
    "remu_p2",
    "remu_c",
    "misc",
];

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // ori a0, x0, -16; srai a1, a0, 4; mulhu a0, a1, a1; sltu a2, a0, a1;
        // slt a3, a0, a2; slti a4, a0, -1; add a0, a2, a3; add a0, a0, a4; ret
        "folded_high" => &[
            0x6513, 0xff00, 0x5593, 0x4045, 0xb533, 0x02b5, 0x3633, 0x00b5, 0x26b3, 0x00c5, 0x2713,
            0xfff5, 0x0533, 0x00d6, 0x0533, 0x00e5, 0x8082,
        ],
        // lui a0, 0x12345; addi a0, a0, 0x678; ret
        "lui_const" => &[0x5537, 0x1234, 0x0513, 0x6785, 0x8082],
        // sub a0, a1, a0; ret
        "sub_neg" => &[0x8533, 0x40a5, 0x8082],
        // neg a0, a0; ret
        "neg" => &[0x0533, 0x40a0, 0x8082],
        // not a0, a0 (xori a0, a0, -1); ret
        "not_" => &[0x4513, 0xfff5, 0x8082],
        // andi a0, a0, 7; ret
        "andi_low" => &[0x891d, 0x8082],
        // andi a0, a0, -8; ret
        "andi_high" => &[0x9961, 0x8082],
        // andi a1, a1, 3; add a0, a0, a1; lbu a0, 0(a0); ret
        "mask_load" => &[0x898d, 0x952e, 0x4503, 0x0005, 0x8082],
        // li a5, 255; and a0, a0, a5; ret
        "and_ff" => &[0x0793, 0x0ff0, 0x8d7d, 0x8082],
        // slt a0, a0, a1; ret
        "cmp" => &[0x2533, 0x00b5, 0x8082],
        // sltu a0, a0, a1; ret
        "cmpu" => &[0x3533, 0x00b5, 0x8082],
        // slti a0, a0, 5; ret
        "slti_" => &[0x2513, 0x0055, 0x8082],
        // srli a0, a0, 4; ret
        "srli_" => &[0x8111, 0x8082],
        // li a5, 36; srl a0, a0, a5; ret (the amount is taken mod 32)
        "srl_c" => &[0x0793, 0x0240, 0x5533, 0x00f5, 0x8082],
        // li a5, 3; sll a0, a0, a5; ret
        "sll_c" => &[0x478d, 0x1533, 0x00f5, 0x8082],
        // li a5, 20; mul a0, a0, a5; ret
        "mul_c" => &[0x47d1, 0x0533, 0x02f5, 0x8082],
        // li a5, 16; remu a0, a0, a5; ret
        "remu_p2" => &[0x47c1, 0x7533, 0x02f5, 0x8082],
        // li a5, 10; remu a0, a0, a5; ret
        "remu_c" => &[0x47a9, 0x7533, 0x02f5, 0x8082],
        // or, xor, ori, srai, sra, div, rem, mulhu, mulhsu, divu, remu, and, xori 7, sll, srl, mul of a0 and a1 (unknown words); mv a0, a2; ret
        "misc" => &[
            0x6633, 0x00b5, 0x46b3, 0x00b5, 0x6713, 0x0055, 0x5793, 0x4035, 0x5833, 0x40b5, 0x48b3,
            0x02b5, 0x6633, 0x02b5, 0x36b3, 0x02b5, 0x2733, 0x02b5, 0x57b3, 0x02b5, 0x7833, 0x02b5,
            0x78b3, 0x00b5, 0x4613, 0x0075, 0x16b3, 0x00b5, 0x5733, 0x00b5, 0x07b3, 0x02b5, 0x8532,
            0x8082,
        ],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`: parameters `x` (a0) and `y` (a1), the exit claim of the
/// function.
pub fn ann(name: &str) -> String {
    let (post, extra) = match name {
        "folded_high" => ("out    a0: int(3)", ""),
        "lui_const" => ("out    a0: int(305419896)", ""),
        "sub_neg" => ("out    a0: int(y - x)", ""),
        "neg" => ("out    a0: int(0 - x)", ""),
        "not_" => ("out    a0: int(-1 - x)", ""),
        "andi_low" => ("out    a0: int(r)", "where  0 ≤ r ≤ 7, 8 ∣ x - r"),
        "andi_high" => ("out    a0: int(r)", "where  8 ∣ r, r ≤ x, x < r + 8"),
        "and_ff" => ("out    a0: int(r)", "where  0 ≤ r < 256, 256 ∣ x - r"),
        "cmp" | "cmpu" | "slti_" => ("out    a0: int(r)", "where  0 ≤ r ≤ 1"),
        "srli_" | "srl_c" => ("out    a0: int(r)", "where  0 ≤ r < 268435456"),
        "sll_c" => ("out    a0: int(8 * x)", ""),
        "mul_c" => ("out    a0: int(20 * x)", ""),
        "remu_p2" => ("out    a0: int(r)", "where  0 ≤ r ≤ 15, 16 ∣ x - r"),
        "remu_c" => ("out    a0: int(r)", "where  0 ≤ r ≤ 9"),
        _ => ("out    a0: int", ""),
    };
    let borrow = if name == "mask_load" {
        "#:   borrow p ↦ bytes[4] ro\n"
    } else {
        ""
    };
    let (params, ins) = if name == "mask_load" {
        ("[p, x, y]", "a0: int(p), a1: int(x)")
    } else {
        ("[x, y]", "a0: int(x), a1: int(y)")
    };
    let mut s = format!("#: fn {name} {params}\n#:   in     {ins}\n{borrow}#:   {post}\n");
    if !extra.is_empty() {
        s.push_str(&format!("#:   {extra}\n"));
    }
    s.push_str("#:   stack  0\n");
    s
}

/// (name, the text of its `.ann` to replace, the replacement): a variant that claims what the code
/// does not give. Each is refused, and the unchanged text is accepted.
pub const REFUSED: &[(&str, &str, &str)] = &[
    ("folded_high", "int(3)", "int(2)"),
    ("lui_const", "int(305419896)", "int(305419897)"),
    ("sub_neg", "int(y - x)", "int(x - y)"),
    ("neg", "int(0 - x)", "int(x)"),
    ("not_", "int(-1 - x)", "int(0 - x)"),
    ("andi_low", "0 ≤ r ≤ 7", "0 ≤ r ≤ 6"),
    ("andi_low", "8 ∣ x - r", "16 ∣ x - r"),
    ("andi_high", "8 ∣ r", "16 ∣ r"),
    ("andi_high", "x < r + 8", "x < r + 7"),
    ("and_ff", "r < 256", "r < 255"),
    ("cmp", "0 ≤ r ≤ 1", "r = 0"),
    ("cmpu", "0 ≤ r ≤ 1", "r = 1"),
    ("slti_", "0 ≤ r ≤ 1", "r = 1"),
    ("srli_", "r < 268435456", "r < 134217728"),
    ("srl_c", "r < 268435456", "r < 134217728"),
    ("sll_c", "int(8 * x)", "int(7 * x)"),
    ("mul_c", "int(20 * x)", "int(21 * x)"),
    ("remu_p2", "r ≤ 15", "r ≤ 14"),
    ("remu_c", "r ≤ 9", "r ≤ 8"),
    ("misc", "out    a0: int", "out    a0: int(x)"),
    // the byte at p + (x & 3) needs 4 bytes
    ("mask_load", "bytes[4]", "bytes[3]"),
];
