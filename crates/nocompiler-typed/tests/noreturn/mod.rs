//! Hand-written programs with a path that the entry constraint rules out (unit U11, dead types),
//! with the `.ann` text of each. Shared by `rv32_check.rs` and `rv32_lean.rs`. The parcels are the
//! output of `llvm-mc -triple=riscv32 -mattr=+m,+c -filetype=obj` (and `llvm-objdump -d`) for the
//! assembler text in the comment of each; the `jal ra` goes 4096 bytes on, outside the function,
//! to no function of a table (as `check_lock_nonzero`'s call to `__assert_func` does).

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The programs, in the order they are listed in the test files.
pub const NAMES: &[&str] = &["dead_load", "dead_join", "dead_call", "dead_tail"];

/// The entry constraint that makes `a0` not 0 (an `int(p)` is a word modulo 2^32, so `p ≠ 0` alone
/// would not do).
pub const NONZERO: &str = "where  0 < p ∧ p < 2^32";

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // bnez a0, 1f; lw a0, 0(a1); 1: ret  (the load is outside every range: dead or refused)
        "dead_load" => &[0xe111, 0x4188, 0x8082],
        // beqz a0, 1f; li a1, 1; 1: mv a0, a1; ret  (the taken edge, dead, goes into a join)
        "dead_join" => &[0xc111, 0x4585, 0x852e, 0x8082],
        // bnez a0, 1f; addi sp, sp, -16; sw ra, 12(sp); jal ra, .+4096; 1: ret
        "dead_call" => &[0xe509, 0x1141, 0xc606, 0x10ef, 0x0000, 0x8082],
        // beqz a0, 1f; ret; 1: addi sp, sp, -16; sw ra, 12(sp); jal ra, .+4096  (the call is the
        // last instruction: nothing follows it in the function)
        "dead_tail" => &[0xc111, 0x8082, 0x1141, 0xc606, 0x10ef, 0x0000],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`: parameters `p` (a0) and `q` (a1), `a0` not 0.
pub fn ann(name: &str) -> String {
    let out = if name == "dead_join" {
        "#:   out    a0: int(1)\n"
    } else {
        ""
    };
    // the return of `dead_load` joins the load's edge (an unknown word in a0) and the taken one
    let join = if name == "dead_load" {
        "\n[at .Ldead_load_4]\n#: join a0: int\n"
    } else {
        ""
    };
    format!(
        "#: fn {name} [p, q]\n#:   in     a0: int(p), a1: int(q)\n#:   {NONZERO}\n{out}#:   stack  0\n{join}"
    )
}

/// (name, the text of its `.ann` to replace, the replacement): the path is no longer dead, and the
/// function is refused where its instructions do something the checker does not allow.
pub const REFUSED: &[(&str, &str, &str)] = &[
    // p = 2^32 is a model of `p ≠ 0 ∧ 2^32 ∣ p`
    ("dead_load", NONZERO, "where  p ≠ 0"),
    ("dead_load", NONZERO, "where  0 ≤ p ∧ p < 2^32"),
    // p = 0 allowed: both edges into the join are live, so it needs an annotation, and there a1
    // is any word (1 on one edge, q on the other)
    (
        "dead_join",
        "where  0 < p ∧ p < 2^32\n#:   out    a0: int(1)\n#:   stack  0\n",
        "where  0 ≤ p ∧ p < 2^32\n#:   out    a0: int(1)\n#:   stack  0\n\n[at .Ldead_join_4]\n#: join a1: int\n",
    ),
];
