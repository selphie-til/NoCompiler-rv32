//! Hand-written programs that read (unit U14b) or write (unit U14c) the peripheral window, with the
//! `.ann` text of each.
//! Shared by `rv32_check.rs` and `rv32_lean.rs`. The parcels are the output of `llvm-mc
//! -triple=riscv32 -mattr=+m,+c -filetype=obj` (and `llvm-objdump -d`) for the assembler text in the
//! comment of each.
//!
//! A `lw` whose address the checker shows to be a 4-aligned word of `[0x60000000, 0x600D0000)` is
//! accepted, and its destination is a fresh unknown word every time. The refused programs and
//! variants each miss one condition: the width, the lower or upper bound, the alignment, or they
//! use the value read as a pointer or claim something of it.
//!
//! A `sw` whose address the checker shows to be a 4-aligned word of the window apart from every
//! block of `io_deny()` is accepted, and the type does not change (`STORE_NAMES`). The refused stores
//! hit a block of `io_deny()` (its first or last word), or miss the width, the alignment or the
//! window.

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
        // lui a4, 0x60095; lw a5, 0(a4); andi a5, a5, -2; sw a5, 0(a4); ret
        // (the bytes of spi_flash_encryption_hal_disable: HP_SYSTEM)
        "ios_hp" => &[0x5737, 0x6009, 0x431c, 0x9bf9, 0xc31c, 0x8082],
        // sw a1, 0(a0); ret
        "ios_param" => &[0xc10c, 0x8082],
        // addi sp, sp, -16; sw ra, 12(sp); lui a5, 0x60095; sw a0, 0(a5); lw ra, 12(sp);
        // addi sp, sp, 16; ret  (the slot of ra survives the store to the window)
        "ios_frame" => &[
            0x1141, 0xc606, 0x57b7, 0x6009, 0xc388, 0x40b2, 0x0141, 0x8082,
        ],
        // lui a5, 0x60002; sw a0, -4(a5); ret  (0x60001ffc, the word before MSPI0)
        "ios_before" => &[0x27b7, 0x6000, 0xae23, 0xfea7, 0x8082],
        // lui a5, 0x60004; sw a0, 0(a5); ret  (0x60004000, the word after MSPI1)
        "ios_after" => &[0x47b7, 0x6000, 0xc388, 0x8082],
        // lui a5, 0x600c8; addi a5, a5, 0; li a4, 31; sw a4, 364(a5); ret
        // (the bytes of esp_cache_err_clear_active_err: 0x600c816c, CACHE's
        // L1_CACHE_ACS_FAIL_INT_CLR, a word unit U21a opened)
        "ios_cache_clr" => &[
            0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa623, 0x16e7, 0x8082,
        ],
        // lui a5, 0x600c8; addi a5, a5, 0; li a4, 31; sw a4, 4(a5); ret
        // (0x600c8004, CACHE's L1_CACHE_CTRL, still denied)
        "ios_cache" => &[
            0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa223, 0x00e7, 0x8082,
        ],
        // lui a5, 0x60002; sw a0, 0(a5); ret  (0x60002000, the first word of MSPI0)
        "ios_first" => &[0x27b7, 0x6000, 0xc388, 0x8082],
        // lui a5, 0x60004; sw a0, -4(a5); ret  (0x60003ffc, the last word of MSPI1)
        "ios_last" => &[0x47b7, 0x6000, 0xae23, 0xfea7, 0x8082],
        // lui a5, 0x60095; sb a0, 0(a5); ret
        "ios_byte" => &[0x57b7, 0x6009, 0x8023, 0x00a7, 0x8082],
        // lui a5, 0x60095; sh a0, 0(a5); ret
        "ios_half" => &[0x57b7, 0x6009, 0x9023, 0x00a7, 0x8082],
        // lui a5, 0x60095; sw a0, 2(a5); ret  (0x60095002, misaligned)
        "ios_misaligned" => &[0x57b7, 0x6009, 0xa123, 0x00a7, 0x8082],
        // lui a5, 0x600d0; sw a0, -2(a5); ret  (0x600cfffe: two bytes past the end, in CACHE)
        "ios_straddle" => &[0x07b7, 0x600d, 0xaf23, 0xfea7, 0x8082],
        // lui a5, 0x600d0; sw a0, 0(a5); ret  (0x600d0000, the end of the window)
        "ios_past" => &[0x07b7, 0x600d, 0xc388, 0x8082],
        // lui a5, 0x60000; sw a0, -4(a5); ret  (0x5ffffffc, below the window)
        "ios_below" => &[0x07b7, 0x6000, 0xae23, 0xfea7, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The entry constraint of `io_param`: `p` is a 4-aligned word of the window.
pub const PARAM_PRE: &str = "where  1610612736 ≤ p ∧ p + 4 ≤ 1611464704 ∧ 4 ∣ p";

/// The entry constraint of `ios_param`: `p` is a 4-aligned word of HP_SYSTEM,
/// `[0x60095000, 0x60096000)`.
pub const STORE_PRE: &str = "where  1611223040 ≤ p ∧ p + 4 ≤ 1611227136 ∧ 4 ∣ p";

/// The `.ann` text of the function `name`: safety only. A load program has `out a0: int`; a store
/// program gives nothing, and `ios_frame` has a 16-byte frame. `io_param` takes the address `p` in
/// a0 under `PARAM_PRE`, `ios_param` takes `p` in a0 and the value in a1 under `STORE_PRE`; the
/// others take nothing.
pub fn ann(name: &str) -> String {
    if name == "ios_param" {
        format!(
            "#: fn {name} [p, v]\n#:   in     a0: int(p), a1: int(v)\n#:   {STORE_PRE}\n#:   stack  0\n"
        )
    } else if name.starts_with("ios_") {
        let stack = if name == "ios_frame" { 16 } else { 0 };
        format!("#: fn {name} []\n#:   stack  {stack}\n")
    } else if name == "io_param" {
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

/// The accepted store programs (U14c).
pub const STORE_NAMES: &[&str] = &[
    "ios_hp",
    "ios_param",
    "ios_frame",
    "ios_before",
    "ios_after",
    "ios_cache_clr",
];

/// (name, from, to, byte offset): a variant of `ios_param`'s `.ann` whose range for `p` reaches a
/// block of `io_deny()`; the checker refuses it at the store.
pub const STORE_REFUSED: &[(&str, &str, &str, u32)] = &[
    // p may be 0x60098000, the first word of TEE
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611231232 ≤ p ∧ p + 4 ≤ 1611235332",
        0,
    ),
    // p may be 0x60001ffc .. 0x60002000: the last word of UART1 or the first of MSPI0
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610620924 ≤ p ∧ p + 4 ≤ 1610620932",
        0,
    ),
    // p may be misaligned
    ("ios_param", " ∧ 4 ∣ p", "", 0),
    // unit U18c: p may be MODEM_SYSCON + 0x10 (MODEM_RST_CONF), between the two clock registers
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611308036 ≤ p ∧ p + 4 ≤ 1611308056",
        0,
    ),
    // p may be MODEM_LPCON + 0x10 (MODEM_SRC_CLK_CONF), just after the low-power clock selects
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611329540 ≤ p ∧ p + 4 ≤ 1611329556",
        0,
    ),
    // p may be MODEM_LPCON + 0x24 (RST_CONF)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611329572 ≤ p ∧ p + 4 ≤ 1611329576",
        0,
    ),
    // p may be 0x60093000, PAU's REGDMA_CONF (PAU_START)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611214848 ≤ p ∧ p + 4 ≤ 1611214852",
        0,
    ),
    // p may be 0x6001affc, the last word of PSARM_MEM_MONITOR
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610723324 ≤ p ∧ p + 4 ≤ 1610723328",
        0,
    ),
    // unit U21a: p may be MSPI0 + 0x348 to + 0x350 (XTS_PHYSICAL_ADDRESS, XTS_TRIGGER,
    // XTS_RELEASE), between XTS_DESTINATION and XTS_DESTROY
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610621764 ≤ p ∧ p + 4 ≤ 1610621784",
        0,
    ),
    // p may be INTPRI + 0x94 (CPU_INTR_FROM_CPU_1)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611419792 ≤ p ∧ p + 4 ≤ 1611419800",
        0,
    ),
    // p may be CACHE + 0x168 (L1_CACHE_ACS_FAIL_INT_ENA)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611432296 ≤ p ∧ p + 4 ≤ 1611432304",
        0,
    ),
];

/// (name, from, to): a variant of `ios_param`'s `.ann` whose range for `p` is one of the words unit
/// U21a cut out of MSPI0, INTPRI and CACHE; the checker accepts it.
pub const STORE_OPENED: &[(&str, &str, &str)] = &[
    // MSPI0 + 0x344 (XTS_DESTINATION)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610621764 ≤ p ∧ p + 4 ≤ 1610621768",
    ),
    // MSPI0 + 0x354 (XTS_DESTROY)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610621780 ≤ p ∧ p + 4 ≤ 1610621784",
    ),
    // MSPI0 + 0x38c (XTS_PSEUDO_ROUND_CONF)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1610621836 ≤ p ∧ p + 4 ≤ 1610621840",
    ),
    // INTPRI + 0x90 (CPU_INTR_FROM_CPU_0)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611419792 ≤ p ∧ p + 4 ≤ 1611419796",
    ),
    // CACHE + 0x16c (L1_CACHE_ACS_FAIL_INT_CLR)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611432300 ≤ p ∧ p + 4 ≤ 1611432304",
    ),
];

/// (name, from, to): a variant of `ios_param`'s `.ann` whose range for `p` lies in the clock
/// registers of the modem blocks a store may write (unit U18c); the checker accepts it.
pub const STORE_MODEM: &[(&str, &str, &str)] = &[
    // MODEM_SYSCON + 0x4 (CLK_CONF)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611308036 ≤ p ∧ p + 4 ≤ 1611308040",
    ),
    // MODEM_SYSCON + 0x14 (CLK_CONF1)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611308052 ≤ p ∧ p + 4 ≤ 1611308056",
    ),
    // MODEM_LPCON + 0x4 to + 0xF (LP_TIMER_CONF, COEX_LP_CLK_CONF, WIFI_LP_CLK_CONF)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611329540 ≤ p ∧ p + 4 ≤ 1611329552",
    ),
    // MODEM_LPCON + 0x18 (CLK_CONF)
    (
        "ios_param",
        "1611223040 ≤ p ∧ p + 4 ≤ 1611227136",
        "1611329560 ≤ p ∧ p + 4 ≤ 1611329564",
    ),
];

/// (name, byte offset): store programs refused at the store with their `ann`.
pub const STORE_REFUSED_CODE: &[(&str, u32)] = &[
    ("ios_cache", 0xa),
    ("ios_first", 4),
    ("ios_last", 4),
    ("ios_byte", 4),
    ("ios_half", 4),
    ("ios_misaligned", 4),
    ("ios_straddle", 4),
    ("ios_past", 4),
    ("ios_below", 4),
];
