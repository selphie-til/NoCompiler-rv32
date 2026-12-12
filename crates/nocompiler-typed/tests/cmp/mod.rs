//! Hand-written programs whose comparison branches (`bltu`, `bgeu`, `blt`, `bge`) give the facts
//! they rely on (unit U13), with the `.ann` text of each. Shared by `rv32_check.rs` and
//! `rv32_lean.rs`. The parcels are the output of `llvm-mc -triple=riscv32 -mattr=+m,+c
//! -filetype=obj` (and `llvm-objdump -d`) for the assembler text in the comment of each.
//!
//! The `cmp_*` programs have a `lw` out of every range on the path that the comparison rules out
//! (dead, or refused at `[load]`); the `bounds_*` programs index a borrowed range after a bounds
//! check.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The programs, in the order they are listed in the test files.
pub const NAMES: &[&str] = &["cmp_u", "cmp_s", "cmp_wrap", "bounds_u", "bounds_s"];

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // li a5, 5; bgeu a5, a0, 1f; lw a0, 0(a1); 1: ret  (`assert(p <= 5)`, unsigned)
        "cmp_u" => &[0x4795, 0xf363, 0x00a7, 0x4188, 0x8082],
        // li a5, -1; blt a5, a0, 1f; lw a0, 0(a1); 1: ret  (`assert(p > -1)`, signed)
        "cmp_s" => &[0x57fd, 0xc363, 0x00a7, 0x4188, 0x8082],
        // lui a5, 0xfffff; blt a0, a5, 1f; lw a0, 0(a1); 1: ret  (a5 is -4096 signed, not
        // 0xfffff000: `assert(p < -4096)`)
        "cmp_wrap" => &[0x77fd, 0x4363, 0x00f5, 0x4188, 0x8082],
        // bgeu a2, a1, 1f; add a0, a0, a2; lbu a0, 0(a0); ret; 1: li a0, 0; ret
        "bounds_u" => &[
            0x7663, 0x00b6, 0x9532, 0x4503, 0x0005, 0x8082, 0x4501, 0x8082,
        ],
        // bge a2, a1, 1f; add a0, a0, a2; lbu a0, 0(a0); ret; 1: li a0, 0; ret
        "bounds_s" => &[
            0x5663, 0x00b6, 0x9532, 0x4503, 0x0005, 0x8082, 0x4501, 0x8082,
        ],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The entry constraint of each program under which it is accepted.
pub fn pre(name: &str) -> &'static str {
    match name {
        "cmp_u" => "where  0 ≤ p ∧ p ≤ 5",
        "cmp_s" => "where  0 ≤ p ∧ p < 2^31",
        "cmp_wrap" => "where  -2^31 ≤ p ∧ p < -4096",
        "bounds_u" => "where  0 ≤ i ∧ i < 2^32 ∧ n < 2^32",
        "bounds_s" => "where  0 ≤ i ∧ i < 2^31 ∧ n < 2^31",
        _ => panic!("{name}"),
    }
}

/// The `.ann` text of the function `name`. The `cmp_*` programs take `p` (a0) and `q` (a1), and
/// their return joins the load's edge (an unknown word in a0) and the taken one; the `bounds_*`
/// programs read the byte at `i` (a2) of `n` (a1) bytes at `p` (a0).
pub fn ann(name: &str) -> String {
    let pre = pre(name);
    if name.starts_with("cmp_") {
        format!(
            "#: fn {name} [p, q]\n#:   in     a0: int(p), a1: int(q)\n#:   {pre}\n#:   stack  0\n\n[at .L{name}_8]\n#: join a0: int\n"
        )
    } else {
        format!(
            "#: fn {name} [p, n, i]\n#:   in     a0: int(p), a1: int(n), a2: int(i)\n#:   borrow p ↦ bytes[n] ro\n#:   {pre}\n#:   out    a0: int\n#:   stack  0\n"
        )
    }
}

/// (name, the entry constraint that replaces `pre(name)`): the comparison no longer rules the
/// path out, or no longer bounds the index, so the function is refused at `[load]`. Each one is
/// unsafe on the machine too, but the first of `bounds_u`'s, where the checker is only less precise.
pub const REFUSED: &[(&str, &str)] = &[
    // p = -1 is the word 0xffffffff, which `bgeu 5, a0` does not take
    ("cmp_u", "where  p ≤ 5"),
    // a signed window for an unsigned comparison: the same
    ("cmp_u", "where  -3 ≤ p ∧ p ≤ 5"),
    // off by one: p = 6 reaches the load
    ("cmp_u", "where  0 ≤ p ∧ p ≤ 6"),
    // an unsigned window for a signed comparison: p = 2^31 reads as -2^31, which is not above -1
    ("cmp_s", "where  0 ≤ p ∧ p < 2^32"),
    // read as the unsigned 0xfffff000, a5 would put every p ≤ 5 below it and the load out of
    // reach; signed it is -4096, and no p ≤ 5 is below it
    ("cmp_wrap", "where  0 ≤ p ∧ p ≤ 5"),
    // i not known to be a word in [0, 2^32): no fact, so `p + i` is not known to be in the range
    // (on the machine a negative i is a large word, which `bgeu` does take)
    ("bounds_u", "where  n < 2^32"),
    // an unsigned window for a signed comparison: i = 2^31 + 5 reads as negative, the `bge` falls
    // through, and the byte at p + i is out of the range
    ("bounds_s", "where  0 ≤ i ∧ i < 2^32 ∧ n < 2^32"),
];
