//! Random RV32IMC programs for the semantics oracle (`rv32_semantics.rs`).
//!
//! A program is position-independent apart from where it sits: no relocations, so the bytes
//! of the assembled object are the bytes that run, at `TEXT_BASE`, once linked there. It
//!
//! 1. sets every register itself (`s11` and `sp` to `BUF`, the others to edge-heavy values),
//!    so what the machine starts with does not matter;
//! 2. runs a body of random instructions: every RV32IM instruction, loads and stores to the
//!    scratch buffer `[BUF, BUF + 256)` (aligned, so they succeed), forward branches and
//!    jumps, and every compressed form, written as an explicit `c.` mnemonic where the
//!    assembler would not choose it by itself;
//! 3. stores all 32 registers to the save area `[BUF + 256, BUF + 384)`, which is the state at
//!    the end of the body (stores change no register);
//! 4. loads the arguments of the Linux `write(1, BUF, 384)` and executes ECALL. That ECALL is
//!    where the Lean run stops: `ecall` is outside the profile.
//!
//! What both sides leave in `[BUF, BUF + 384)` is compared: the registers through the save
//! area and the scratch buffer's final contents.

use super::common::{REGS, Rng};
use std::fmt::Write as _;

/// The address the code is linked at (`-Ttext`); `auipc` makes the bytes depend on it.
pub const TEXT_BASE: u32 = 0x1_0000;
/// The address of `.data` (`-Tdata`), which holds the scratch buffer and the save area. The
/// code names it as a constant, so the object needs no relocation.
pub const BUF: u32 = 0x4_0000;
pub const SCRATCH: usize = 256;
pub const DUMP: usize = SCRATCH + 128;

const SP: usize = 2;
const S11: usize = 27;

/// A register the body may write: not `sp` or `s11`, which hold the buffer's address.
fn rd(r: &mut Rng) -> &'static str {
    loop {
        let i = r.below(32) as usize;
        if i != SP && i != S11 {
            return REGS[i];
        }
    }
}
fn rdnz(r: &mut Rng) -> &'static str {
    loop {
        let d = rd(r);
        if d != "zero" {
            return d;
        }
    }
}
fn rs(r: &mut Rng) -> &'static str {
    REGS[r.below(32) as usize]
}
/// The registers x8 to x15 the compressed forms with 3-bit fields can name.
const PRIME: [&str; 8] = ["s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5"];
fn prime(r: &mut Rng) -> &'static str {
    r.pick(&PRIME)
}
fn rs_nz(r: &mut Rng) -> &'static str {
    loop {
        let s = rs(r);
        if s != "zero" {
            return s;
        }
    }
}

/// Values that make multiplication, division and comparison interesting.
fn value(r: &mut Rng) -> i32 {
    match r.below(12) {
        0 => 0,
        1 => -1,
        2 => 1,
        3 => i32::MIN,
        4 => i32::MAX,
        5 => i32::MIN + 1,
        6 => 0xffff,
        7 => r.below(32) as i32,
        8 => -2,
        _ => r.next() as u32 as i32,
    }
}

fn imm12(r: &mut Rng) -> i64 {
    match r.below(8) {
        0 => -1,
        1 => 0,
        2 => 2047,
        3 => -2048,
        _ => r.below(4096) as i64 - 2048,
    }
}

/// An instruction the assembler cannot make shorter than 4 bytes, to be skipped by a jump.
fn skipped4(r: &mut Rng) -> String {
    format!(
        ".option push\n  .option norvc\n  addi {}, {}, {}\n  .option pop",
        rdnz(r),
        rs(r),
        imm12(r)
    )
}

fn compressed(r: &mut Rng, label: &mut usize) -> String {
    match r.below(22) {
        0 => format!("c.addi {}, {}", rdnz(r), nonzero(r, -32, 31)),
        1 => format!("c.li {}, {}", rdnz(r), r.below(64) as i64 - 32),
        2 => {
            // c.lui: rd not x0 or x2, a nonzero 6-bit immediate; the negative half is
            // written as the top of the 20-bit field.
            let mut d = rdnz(r);
            while d == "sp" {
                d = rdnz(r);
            }
            let imm = match r.below(2) {
                0 => 1 + r.below(31),
                _ => 0xfffe0 + r.below(32),
            };
            format!("c.lui {d}, {imm}")
        }
        3 => format!("c.slli {}, {}", rdnz(r), 1 + r.below(31)),
        4 => format!("c.srli {}, {}", prime(r), 1 + r.below(31)),
        5 => format!("c.srai {}, {}", prime(r), 1 + r.below(31)),
        6 => format!("c.andi {}, {}", prime(r), r.below(64) as i64 - 32),
        7 => format!("c.sub {}, {}", prime(r), prime(r)),
        8 => format!("c.xor {}, {}", prime(r), prime(r)),
        9 => format!("c.or {}, {}", prime(r), prime(r)),
        10 => format!("c.and {}, {}", prime(r), prime(r)),
        11 => format!("c.mv {}, {}", rdnz(r), rs_nz(r)),
        12 => format!("c.add {}, {}", rdnz(r), rs_nz(r)),
        13 => "c.nop".to_string(),
        14 => format!("c.addi4spn {}, sp, {}", prime(r), 4 * (1 + r.below(255))),
        15 => format!("c.lwsp {}, {}(sp)", rdnz(r), 4 * r.below(64)),
        16 => format!("c.swsp {}, {}(sp)", rs(r), 4 * r.below(64)),
        17 => {
            // The base register of c.lw / c.sw is one of x8..x15: put the buffer there.
            let base = prime(r);
            if r.below(2) == 0 {
                format!(
                    "c.mv {base}, s11\n  c.lw {}, {}({base})",
                    prime(r),
                    4 * r.below(32)
                )
            } else {
                format!(
                    "c.mv {base}, s11\n  c.sw {}, {}({base})",
                    prime(r),
                    4 * r.below(32)
                )
            }
        }
        18 => {
            // sp moves and comes back before anything uses it.
            let n = 16 * (1 + r.below(31));
            format!("c.addi16sp sp, {n}\n  c.addi16sp sp, -{n}")
        }
        19 => {
            *label += 1;
            let l = *label;
            let skipped = if r.below(2) == 0 {
                skipped4(r)
            } else {
                format!("c.addi {}, 1", rdnz(r))
            };
            match r.below(4) {
                0 => format!("c.j .L{l}\n  {skipped}\n.L{l}:"),
                1 => format!("c.jal .L{l}\n  {skipped}\n.L{l}:"),
                2 => format!("c.beqz {}, .L{l}\n  {skipped}\n.L{l}:", prime(r)),
                _ => format!("c.bnez {}, .L{l}\n  {skipped}\n.L{l}:", prime(r)),
            }
        }
        // Indirect jumps through a register: auipc (4 bytes), c.addi (2), c.jr/c.jalr (2) put
        // the target 8 bytes on, and 12 skips a 4-byte instruction.
        20 | 21 => {
            let t = rdnz(r);
            let (n, skip) = if r.below(2) == 0 {
                (8, String::new())
            } else {
                (12, format!("\n  {}", skipped4(r)))
            };
            let j = if r.below(2) == 0 { "c.jr" } else { "c.jalr" };
            format!("auipc {t}, 0\n  c.addi {t}, {n}\n  {j} {t}{skip}")
        }
        _ => unreachable!(),
    }
}

fn nonzero(r: &mut Rng, lo: i64, hi: i64) -> i64 {
    loop {
        let v = lo + r.below((hi - lo + 1) as u64) as i64;
        if v != 0 {
            return v;
        }
    }
}

fn instr(r: &mut Rng, label: &mut usize) -> String {
    const R: &[&str] = &[
        "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
        "mulhsu", "mulhu", "div", "divu", "rem", "remu",
    ];
    const I: &[&str] = &["addi", "slti", "sltiu", "xori", "ori", "andi"];
    const SH: &[&str] = &["slli", "srli", "srai"];
    const LD: &[(&str, u64)] = &[("lb", 1), ("lh", 2), ("lw", 4), ("lbu", 1), ("lhu", 2)];
    const ST: &[(&str, u64)] = &[("sb", 1), ("sh", 2), ("sw", 4)];
    const BR: &[&str] = &["beq", "bne", "blt", "bge", "bltu", "bgeu"];
    match r.below(32) {
        0..=6 => {
            let (a, b) = (rs(r), rs(r));
            // Same operand twice now and then: the register-aliasing cases.
            let b = if r.below(8) == 0 { a } else { b };
            format!("{} {}, {a}, {b}", r.pick(R), rd(r))
        }
        7 | 8 => format!("{} {}, {}, {}", r.pick(I), rd(r), rs(r), imm12(r)),
        9 => format!("{} {}, {}, {}", r.pick(SH), rd(r), rs(r), r.below(32)),
        10 => format!("lui {}, {}", rd(r), r.below(1 << 20)),
        11 => format!("auipc {}, {}", rd(r), r.below(1 << 20)),
        12 | 13 => format!("li {}, {}", rd(r), value(r)),
        14 | 15 => {
            let (op, w) = LD[r.below(LD.len() as u64) as usize];
            format!("{op} {}, {}(s11)", rd(r), w * r.below(SCRATCH as u64 / w))
        }
        16 | 17 => {
            let (op, w) = ST[r.below(ST.len() as u64) as usize];
            format!("{op} {}, {}(s11)", rs(r), w * r.below(SCRATCH as u64 / w))
        }
        18 | 19 => {
            *label += 1;
            let skipped = skipped4(r);
            format!(
                "{} {}, {}, .L{label}\n  {skipped}\n.L{label}:",
                r.pick(BR),
                rs(r),
                rs(r)
            )
        }
        20 => {
            *label += 1;
            let skipped = skipped4(r);
            format!("jal {}, .L{label}\n  {skipped}\n.L{label}:", rd(r))
        }
        21 => {
            // jalr: the target is (t + 9) & ~1, 8 bytes past the auipc, which is the next
            // instruction (or, with 13, the one after a skipped instruction).
            let t = rdnz(r);
            let (off, skip) = if r.below(2) == 0 {
                (9, String::new())
            } else {
                (13, format!("\n  {}", skipped4(r)))
            };
            format!("auipc {t}, 0\n  jalr {}, {off}({t}){skip}", rd(r))
        }
        _ => compressed(r, label),
    }
}

/// Program number `seed`, as assembly text (LLVM syntax).
pub fn program(seed: u64) -> String {
    let mut r = Rng::new(seed + 1000);
    let mut s = String::from(".text\n.globl _start\n_start:\n");
    writeln!(s, "  lui s11, {}", BUF >> 12).unwrap();
    s.push_str("  mv sp, s11\n");
    for (i, name) in REGS.iter().enumerate().skip(1) {
        if i != SP && i != S11 {
            writeln!(s, "  li {name}, {}", value(&mut r)).unwrap();
        }
    }
    let mut label = 0;
    for _ in 0..120 {
        writeln!(s, "  {}", instr(&mut r, &mut label)).unwrap();
    }
    for (i, name) in REGS.iter().enumerate() {
        writeln!(s, "  sw {name}, {}(s11)", SCRATCH + 4 * i).unwrap();
    }
    s.push_str(&dump_and_exit());
    s.push_str(".data\n.balign 4\nbuf:\n");
    for _ in 0..SCRATCH / 4 {
        writeln!(s, "  .word {:#x}", r.next() as u32).unwrap();
    }
    writeln!(s, "  .zero {}", DUMP - SCRATCH).unwrap();
    s
}

/// `write(1, BUF, DUMP)` then `exit(0)`, the Linux riscv32 system calls 64 and 93. The first
/// ECALL is the Lean run's end.
pub fn dump_and_exit() -> String {
    format!(
        "  li a7, 64\n  li a0, 1\n  mv a1, s11\n  li a2, {DUMP}\ndump_ecall:\n  ecall\n  li a7, 93\n  li a0, 0\n  ecall\n"
    )
}
