//! The hand-written parcel sequences of `lean/TypedTests/RV32Frame.lean` (unit U8, stack frames),
//! with the `.ann` text of each: the same code the Lean file decides with hand-written records,
//! here decided with the records `infer` makes. Shared by `rv32_check.rs` and `rv32_lean.rs`.

#![allow(dead_code)]

use nocompiler_rv::rv32_elf::Code;

const BASE: u32 = 0x4200_0000;

/// The parcels of a hand-written function, by name.
pub fn code(name: &str) -> Option<Code> {
    let halves: &[u16] = match name {
        // addi sp,-16; sw ra,12(sp); sw s0,8(sp); mv s0,a0; addi s0,1; mv a0,s0;
        // lw s0,8(sp); lw ra,12(sp); addi sp,16; ret
        "frame" | "frame_stack8" => &[
            0x1141, 0xc606, 0xc422, 0x842a, 0x0405, 0x8522, 0x4422, 0x40b2, 0x0141, 0x8082,
        ],
        // the same with `c.lwsp s0, 8(sp)` replaced by `c.nop`
        "no_restore" => &[
            0x1141, 0xc606, 0xc422, 0x842a, 0x0405, 0x8522, 0x0001, 0x40b2, 0x0141, 0x8082,
        ],
        // addi sp,-16; sw s0,8(sp); li a5,0; L: bne a5,a1,body; lw s0,8(sp); addi sp,16; ret;
        // body: lw a4,8(sp); addi a5,1; j L
        "frame_loop" => &[
            0x1141, 0xc422, 0x4781, 0x9563, 0x00b7, 0x4422, 0x0141, 0x8082, 0x4722, 0x0785, 0xbfcd,
        ],
        // addi sp,-16; sw s0,-4(sp); addi sp,16; ret
        "below" => &[0x1141, 0x2e23, 0xfe81, 0x0141, 0x8082],
        // addi sp,-16; sw s0,8(sp); addi sp,16; lw s0,-8(sp); ret
        "after_restore" => &[0x1141, 0xc422, 0x0141, 0x2403, 0xff81, 0x8082],
        // addi sp,-16; sw s0,8(sp); addi sp,16; addi sp,-16; lw s0,8(sp); addi sp,16; ret
        "relower" => &[0x1141, 0xc422, 0x0141, 0x1141, 0x4422, 0x0141, 0x8082],
        // addi sp,-16; sw s0,8(sp); sb zero,9(sp); lw s0,8(sp); addi sp,16; ret
        "byte_over" => &[0x1141, 0xc422, 0x04a3, 0x0001, 0x4422, 0x0141, 0x8082],
        // addi sp,-16; sw ra,10(sp); addi sp,16; ret
        "misaligned" => &[0x1141, 0x2523, 0x0011, 0x0141, 0x8082],
        // (unit U15c, gp is never written) addi gp,4; ret
        "gp_write" => &[0x0191, 0x8082],
        // addi gp,4; addi gp,-4; ret
        "gp_restore" => &[0x0191, 0x11f1, 0x8082],
        // c.lwsp gp,0(sp); ret
        "gp_load" => &[0x4182, 0x8082],
        // auipc gp,0; ret
        "gp_auipc" => &[0x0197, 0x0000, 0x8082],
        _ => return None,
    };
    Some(Code {
        base: BASE,
        halves: halves.to_vec(),
    })
}

/// The `.ann` text of the function `name`, with `stack` bytes of stack.
pub fn ann(name: &str, stack: u32) -> String {
    let sig =
        format!("#: fn {name} [p, q]\n#:   in     a0: int(p), a1: int(q)\n#:   stack  {stack}\n");
    match name {
        "frame_loop" => format!(
            "#: fn {name} [p, q]\n#:   in     a0: int(p), a1: int(q)\n#:   where  0 ≤ q ∧ q < 4294967296\n#:   stack  {stack}\n\n[at .L{name}_6]\n#: inv [i] a5: int(i) where 0 ≤ i ≤ q decreases q − i\n"
        ),
        // gp's value is given (`in gp`, unit U15c), and no instruction may write gp
        "gp_write" | "gp_restore" | "gp_load" | "gp_auipc" => {
            format!("#: fn {name} []\n#:   in     gp: int(1082161924)\n#:   stack  {stack}\n")
        }
        _ => sig,
    }
}

/// (name, stack, the first parcel that fails: `None` for a function the checker accepts, and the
/// rule and message part of its rejection)
pub const REFUSED: &[(&str, u32, usize, &str, &str)] = &[
    // `sw s0, -4(sp)` after `addi sp,-16`: the access is in the stack region and below sp
    (
        "below",
        32,
        1,
        "store",
        "not known to be at or above the current sp",
    ),
    // `lw s0, -8(sp)` at sp = sp0: below sp
    (
        "after_restore",
        16,
        3,
        "load",
        "not known to be at or above the current sp",
    ),
    // sp lowered again: the load is in the stack and the slot is gone, so s0 is not restored
    ("relower", 16, 6, "ret", "not its entry value"),
    // a byte store drops the slot
    ("byte_over", 16, 6, "ret", "not its entry value"),
    ("no_restore", 16, 9, "ret", "not its entry value"),
    // the frame is 16 bytes, `stack 8`
    ("frame_stack8", 8, 0, "sp", "below the entry sp"),
    ("misaligned", 16, 1, "store", "multiple of 4"),
    // (unit U15c) no instruction writes gp, even one that puts it back, a load and an auipc
    (
        "gp_write",
        0,
        0,
        "gp",
        "`addi gp, gp, 4` writes gp; gp is never written",
    ),
    (
        "gp_restore",
        0,
        0,
        "gp",
        "`addi gp, gp, 4` writes gp; gp is never written",
    ),
    ("gp_load", 0, 0, "gp", "`lw gp, 0(sp)` writes gp"),
    ("gp_auipc", 0, 0, "gp", "`auipc gp, 0` writes gp"),
];
