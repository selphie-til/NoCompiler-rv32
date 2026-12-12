//! Hand-written programs with CSR instructions (docs/rv32/u19-zicsr-design.md), with the `.ann`
//! text of each. Shared by `rv32_check.rs` and `rv32_lean.rs`. The parcels are the output of
//! `llvm-mc -triple=riscv32 -mattr=+c,+zicsr -show-encoding` for the assembler text in the comment
//! of each.
//!
//! (unit U19b) A CSR instruction that reads a CSR of `csrRead` is accepted, and its destination is a
//! fresh unknown word every time; (unit U19c) so is one that writes `mintthresh`. The refused
//! programs read a CSR outside `csrRead`, write one outside `csrWrite`, or write sp or gp.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The accepted programs.
pub const NAMES: &[&str] = &[
    "csr_mstatus",
    "csr_twice",
    "csr_kinds",
    "csr_mintthresh",
    "csr_clear",
    "csr_threshi",
];

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // csrr a0, mstatus; ret
        "csr_mstatus" => &[0x2573, 0x3000, 0x8082],
        // rdcycle a1; rdcycle a0; sub a0, a0, a1; ret
        "csr_twice" => &[0x25f3, 0xc000, 0x2573, 0xc000, 0x8d0d, 0x8082],
        // csrr a0, mhartid; csrr a0, mtvec; csrrc a1, mintstatus, zero; csrrsi a2, mintthresh, 0;
        // ret: every way to read without writing, and the other CSRs of csrRead
        "csr_kinds" => &[
            0x2573, 0xf140, 0x2573, 0x3050, 0x35f3, 0xfb10, 0x6673, 0x3470, 0x8082,
        ],
        // csrr a0, 0x345 (mnxti, whose read claims an interrupt); ret
        "csr_mnxti" => &[0x2573, 0x3450, 0x8082],
        // csrrs a0, cycle, a1: rs1 is not x0, so it writes (cycle is not in csrWrite); ret
        "csr_set_cycle" => &[0xa573, 0xc005, 0x8082],
        // csrrsi a0, mstatus, 8: sets MIE; ret
        "csr_set_mie" => &[0x6573, 0x3004, 0x8082],
        // csrw mtvec, a0: the trap vector; ret
        "csr_mtvec" => &[0x1073, 0x3055, 0x8082],
        // csrw pmpcfg0, a0: memory protection; ret
        "csr_pmp" => &[0x1073, 0x3a05, 0x8082],
        // csrrw a0, mintthresh, a0: raises the threshold, a0 gets the old one (the bytes of
        // xPortSetInterruptMaskFromISR without its `li`); ret
        "csr_mintthresh" => &[0x1573, 0x3475, 0x8082],
        // csrw mintthresh, a0 (vPortClearInterruptMaskFromISR); csrr a0, mintthresh; ret
        "csr_clear" => &[0x1073, 0x3475, 0x2573, 0x3470, 0x8082],
        // csrwi mintthresh, 7; csrrsi a0, mintthresh, 8; csrrc a1, mintthresh, a0; ret: the
        // immediate forms, and a set and a clear of bits
        "csr_threshi" => &[0xd073, 0x3473, 0x6573, 0x3474, 0x35f3, 0x3475, 0x8082],
        // csrr sp, mstatus; ret
        "csr_sp" => &[0x2173, 0x3000, 0x8082],
        // csrr gp, mstatus; ret
        "csr_gp" => &[0x21f3, 0x3000, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`: safety only, `out a0: int`. A refused program has a
/// `join` at its `ret` (offset 4), so that the record is made past the refused instruction.
pub fn ann(name: &str) -> String {
    let head = format!("#: fn {name} []\n#:   out    a0: int\n#:   stack  0\n");
    if NAMES.contains(&name) {
        head
    } else {
        format!("{head}\n[at .L{name}_4]\n#: join\n")
    }
}

/// (name, from, to, rule, byte offset): a variant of an accepted program's `.ann` that the checker
/// refuses, by the rule (`Rule::as_str`) at the offset named.
pub const REFUSED: &[(&str, &str, &str, &str, u32)] = &[
    // the two reads are two fresh words: their difference is not known to be 0
    (
        "csr_twice",
        "out    a0: int",
        "out    a0: int(0)",
        "ret",
        0xa,
    ),
];

/// (name, rule, part of the message): programs refused at their first instruction (offset 0).
pub const REFUSED_CODE: &[(&str, &str, &str)] = &[
    (
        "csr_mnxti",
        "profile",
        "reads CSR 0x345, which is not in csrRead",
    ),
    (
        "csr_set_cycle",
        "profile",
        "writes CSR 0xc00, which is not in csrWrite",
    ),
    (
        "csr_set_mie",
        "profile",
        "writes CSR 0x300, which is not in csrWrite",
    ),
    (
        "csr_mtvec",
        "profile",
        "writes CSR 0x305, which is not in csrWrite",
    ),
    (
        "csr_pmp",
        "profile",
        "writes CSR 0x3a0, which is not in csrWrite",
    ),
    ("csr_sp", "sp", ""),
    ("csr_gp", "gp", ""),
];
