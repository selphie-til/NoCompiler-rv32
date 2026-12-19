//! The instruction set a typed assembly file is written for.
//!
//! Annotations, signatures, the solver and the ledger are shared; the target decides only how
//! registers are named, which registers the calling convention fixes, and which checker and
//! Lean module a file goes to. A file's target is given (`--target`) or recognised from its
//! text; an ELF image's from its header (machine and class).
//!
//! `Riscv32` (ESP32-C61, RV32IMC) has a checker for one function of an ELF32 image (`rv32/`,
//! `safe check ELF --function SYM --ann FILE`) and its Lean proof (`safe prove`, the same
//! arguments; `nocompiler-rel`'s `kernel/rv32.rs`): every other command that checks or proves refuses it with [`RISCV32_UNSUPPORTED`] through
//! [`Target::unsupported`], and none falls back to the RV64 checker.

use crate::isa::Reg;

/// What a command that checks or proves says of a `Riscv32` input (`safe check` of an ELF32
/// function excepted).
pub const RISCV32_UNSUPPORTED: &str =
    "riscv32: the type checker and its Lean proof are not implemented yet (Phase 4)";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// RV64IM + Zba + Zbb, LP64.
    Riscv64,
    /// RV32IMC, ILP32 (ESP32-C61). `safe check` of an ELF32 function has a checker; the proof
    /// commands do not yet.
    Riscv32,
    /// A64, AAPCS64. Registers are numbered as the Lean model numbers them: x0 to x30 are 0 to
    /// 30, sp is 31.
    Aarch64,
}

const A64_NAMES: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "sp",
];

impl Target {
    pub fn parse(s: &str) -> Option<Target> {
        match s {
            "riscv64" | "rv64" | "riscv" => Some(Target::Riscv64),
            "riscv32" | "rv32" => Some(Target::Riscv32),
            "aarch64" | "arm64" | "a64" => Some(Target::Aarch64),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Target::Riscv64 => "riscv64",
            Target::Riscv32 => "riscv32",
            Target::Aarch64 => "aarch64",
        }
    }

    /// `Some(message)` for a target the checkers and provers do not handle yet. Every command
    /// that checks or proves asks this before it reads further.
    pub fn unsupported(self) -> Option<&'static str> {
        match self {
            Target::Riscv64 | Target::Aarch64 => None,
            Target::Riscv32 => Some(RISCV32_UNSUPPORTED),
        }
    }

    /// A register named in an annotation.
    pub fn parse_reg(self, s: &str) -> Option<Reg> {
        match self {
            Target::Riscv64 | Target::Riscv32 => Reg::parse(s),
            Target::Aarch64 => match s {
                "sp" => Some(Reg(31)),
                "lr" => Some(Reg(30)),
                "fp" => Some(Reg(29)),
                _ => {
                    let n: u8 = s.strip_prefix('x')?.parse().ok()?;
                    (n < 31 && (!s[1..].starts_with('0') || s == "x0")).then_some(Reg(n))
                }
            },
        }
    }

    pub fn reg_name(self, r: Reg) -> &'static str {
        match self {
            Target::Riscv64 | Target::Riscv32 => r.name(),
            Target::Aarch64 => A64_NAMES[(r.0 & 31) as usize],
        }
    }

    /// Registers an `in` clause may not type: the calling convention fixes them at a call.
    pub fn fixed_at_call(self, r: Reg) -> bool {
        match self {
            // x0 is 0, `jal` writes ra, sp is the caller's
            Target::Riscv64 | Target::Riscv32 => r == Reg(0) || r == Reg(1) || r == Reg(2),
            // `bl` writes x30, sp is the caller's
            Target::Aarch64 => r == Reg(30) || r == Reg(31),
        }
    }

    /// The ELF machine number (`e_machine`).
    pub fn elf_machine(self) -> u16 {
        match self {
            Target::Riscv64 | Target::Riscv32 => 243,
            Target::Aarch64 => 183,
        }
    }

    /// The target of an ELF file, from its header: `e_machine` and the class byte
    /// (`EI_CLASS`: 1 is ELFCLASS32, 2 is ELFCLASS64). EM_RISCV with ELFCLASS32 is RV32, with
    /// ELFCLASS64 RV64; AArch64 is ELFCLASS64 only. Any other class is not a target.
    pub fn of_elf(bytes: &[u8]) -> Option<Target> {
        if bytes.len() < 20 || &bytes[..4] != b"\x7fELF" {
            return None;
        }
        let machine = u16::from_le_bytes([bytes[18], bytes[19]]);
        match (bytes[4], machine) {
            (1, 243) => Some(Target::Riscv32),
            (2, 243) => Some(Target::Riscv64),
            (2, 183) => Some(Target::Aarch64),
            _ => None,
        }
    }

    /// Recognises the target of an assembly file from its instructions: the first mnemonic
    /// that only one of the two instruction sets has. `None` when nothing decides it. The
    /// mnemonics cannot tell RV32 from RV64, so `Riscv32` comes only from the explicit
    /// `#! target riscv32` line.
    pub fn detect(src: &str) -> Option<Target> {
        const A64: &[&str] = &[
            "ldr", "str", "ldp", "stp", "ldrb", "ldrh", "strb", "strh", "cbz", "cbnz", "tbz",
            "tbnz", "subs", "adds", "cmp", "cmn", "movz", "movk", "movn", "adrp", "adr", "b", "bl",
            "blr", "br", "csel", "cset", "csinc", "madd", "msub", "udiv", "sdiv", "lsl", "lsr",
            "asr", "orr", "eor", "ands", "tst", "mvn", "ubfx", "sbfx", "svc",
        ];
        const RV: &[&str] = &[
            "ld", "sd", "lw", "sw", "lb", "sb", "lh", "lbu", "lhu", "lwu", "addi", "addiw", "addw",
            "subw", "jal", "jalr", "beq", "bne", "blt", "bge", "bltu", "bgeu", "beqz", "bnez",
            "li", "lui", "auipc", "ecall", "slli", "srli", "srai", "andi", "ori", "xori", "call",
            "tail", "jr", "mv",
        ];
        // an explicit `#! target aarch64` / `riscv64` / `riscv32` line (a file with no
        // instructions, contracts only, has nothing else to go by)
        for line in src.lines() {
            match line.trim().strip_prefix("#! target ").map(str::trim) {
                Some("aarch64") => return Some(Target::Aarch64),
                Some("riscv64") => return Some(Target::Riscv64),
                Some("riscv32") => return Some(Target::Riscv32),
                _ => {}
            }
        }
        for line in src.lines() {
            let code = line.split("//").next().unwrap_or("");
            let code = match code.find('#') {
                // a RISC-V comment, or an A64 immediate: only text before it can be a mnemonic
                Some(i) => &code[..i],
                None => code,
            };
            let mut rest = code.trim();
            // labels
            while let Some(i) = rest.find(':') {
                let cand = &rest[..i];
                if !cand.is_empty() && !cand.contains(char::is_whitespace) {
                    rest = rest[i + 1..].trim();
                } else {
                    break;
                }
            }
            let mn = rest.split_whitespace().next().unwrap_or("");
            if mn.starts_with('.') || mn.is_empty() {
                continue;
            }
            if mn.starts_with("b.") || A64.contains(&mn) {
                return Some(Target::Aarch64);
            }
            // an operand `#imm` after a comma: A64's immediate (in RISC-V `#` starts a comment,
            // and no instruction ends its operands with a comma)
            if line.split("//").next().unwrap_or("").contains(", #") {
                return Some(Target::Aarch64);
            }
            // registers only A64 has: `w0`–`w30`, `wzr`, `xzr`, `wsp` (RISC-V's `x0`–`x31` are
            // aliases there, so `x` registers decide nothing)
            let a64_reg = |t: &str| {
                matches!(t, "wzr" | "xzr" | "wsp")
                    || t.strip_prefix('w')
                        .and_then(|n| n.parse::<u8>().ok())
                        .is_some_and(|n| n <= 30 && (t == "w0" || !t[1..].starts_with('0')))
            };
            if rest[mn.len()..]
                .split(|c: char| c == ',' || c.is_whitespace() || "[]!".contains(c))
                .any(a64_reg)
            {
                return Some(Target::Aarch64);
            }
            if RV.contains(&mn) {
                return Some(Target::Riscv64);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a64_registers() {
        let t = Target::Aarch64;
        assert_eq!(t.parse_reg("x0"), Some(Reg(0)));
        assert_eq!(t.parse_reg("x30"), Some(Reg(30)));
        assert_eq!(t.parse_reg("lr"), Some(Reg(30)));
        assert_eq!(t.parse_reg("sp"), Some(Reg(31)));
        assert_eq!(t.parse_reg("x31"), None);
        assert_eq!(t.parse_reg("x01"), None);
        assert_eq!(t.parse_reg("a0"), None);
        assert_eq!(t.reg_name(Reg(31)), "sp");
        assert_eq!(Target::Riscv64.parse_reg("a0"), Some(Reg(10)));
    }

    #[test]
    fn riscv32_names() {
        assert_eq!(Target::parse("riscv32"), Some(Target::Riscv32));
        assert_eq!(Target::parse("rv32"), Some(Target::Riscv32));
        // `riscv` stays RV64
        assert_eq!(Target::parse("riscv"), Some(Target::Riscv64));
        let t = Target::Riscv32;
        assert_eq!(t.as_str(), "riscv32");
        assert_eq!(t.elf_machine(), 243);
        assert_eq!(t.parse_reg("a0"), Some(Reg(10)));
        assert_eq!(t.reg_name(Reg(2)), "sp");
        assert!(t.fixed_at_call(Reg(1)) && !t.fixed_at_call(Reg(10)));
        assert_eq!(t.unsupported(), Some(RISCV32_UNSUPPORTED));
        assert_eq!(Target::Riscv64.unsupported(), None);
        assert_eq!(Target::Aarch64.unsupported(), None);
    }

    #[test]
    fn elf_header_class_and_machine() {
        let header = |class: u8, machine: u16| {
            let mut h = vec![0u8; 20];
            h[..4].copy_from_slice(b"\x7fELF");
            h[4] = class;
            h[5] = 1;
            h[18..20].copy_from_slice(&machine.to_le_bytes());
            h
        };
        assert_eq!(Target::of_elf(&header(1, 243)), Some(Target::Riscv32));
        assert_eq!(Target::of_elf(&header(2, 243)), Some(Target::Riscv64));
        assert_eq!(Target::of_elf(&header(2, 183)), Some(Target::Aarch64));
        assert_eq!(Target::of_elf(&header(1, 183)), None);
        assert_eq!(Target::of_elf(&header(1, 40)), None);
        assert_eq!(Target::of_elf(&header(0, 243)), None);
        assert_eq!(Target::of_elf(b"\x7fELF"), None);
    }

    #[test]
    fn riscv32_is_only_explicit() {
        assert_eq!(
            Target::detect("#! target riscv32\nf:\n  ret\n"),
            Some(Target::Riscv32)
        );
        // the mnemonics are RV64's reading
        assert_eq!(
            Target::detect("f:\n  li a0, 0\n  ret\n"),
            Some(Target::Riscv64)
        );
    }

    #[test]
    fn detection() {
        assert_eq!(
            Target::detect("sum:\n  mov x2, #0\n  cbz x1, .L\n"),
            Some(Target::Aarch64)
        );
        assert_eq!(
            Target::detect("sum:\n  li a2, 0\n  beqz a1, .L\n"),
            Some(Target::Riscv64)
        );
        assert_eq!(Target::detect("  .text\n  ret\n"), None);
        assert_eq!(
            Target::detect("bump:\n  add w0, w0, #7\n  ret\n"),
            Some(Target::Aarch64)
        );
        assert_eq!(Target::detect("f:\n  add x10, x11, x12\n  ret\n"), None);
    }
}
