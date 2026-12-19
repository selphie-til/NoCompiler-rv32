//! The RV32IMC instruction set of the ESP32-C61 port, decoded from instruction
//! parcels.
//!
//! This is a second, independent implementation of the decoders in
//! `lean/NoCompiler/RV32/Isa.lean` (`decode`) and `lean/NoCompiler/RV32/Compressed.lean`
//! (`decodeC`, `CInstr.expand`, `decodeAt`). The Lean decoders are the reference:
//! each function here reads the same fields the same way, so that a difference
//! between the two is a bug in one of them. `tests/rv32_decode.rs` compares them,
//! structurally and including the instruction length, on every 16-bit parcel and
//! on several hundred thousand 32-bit words, by running the Lean decoders.
//!
//! Nothing here depends on the RV64 `isa` module: the operations, widths and
//! immediates differ (no `*w` operations, no `ld`/`sd`/`lwu`, 5-bit shift amounts,
//! 13- and 21-bit branch and jump offsets).
//!
//! The six Zicsr instructions decode for every CSR number (unit U19a); which CSRs a
//! run may access is the Lean model's `InstrOk` tables, not the decoder's business.
//!
//! Not in the profile, so decoding gives `None`: ECALL, EBREAK, MRET, WFI and the rest
//! of the SYSTEM opcode with funct3 0 or 4, FENCE, the A, F, D, V and Zb extensions,
//! Zcb, Zcmp, Zcmt, and every reserved encoding.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reg(pub u8);

const ABI: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(ABI[self.0 as usize])
    }
}

/// An operation enum. The assembler mnemonic is also the name of the Lean
/// constructor (`ROp.add`, `LdOp.lbu`, ...), so one literal serves both.
macro_rules! ops {
    ($name:ident { $($v:ident = $s:literal),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($v),* }
        impl $name {
            /// The assembler mnemonic, which is the Lean constructor name.
            pub fn mnemonic(self) -> &'static str { match self { $($name::$v => $s),* } }
        }
    };
}

ops!(BrOp { Beq = "beq", Bne = "bne", Blt = "blt", Bge = "bge", Bltu = "bltu", Bgeu = "bgeu" });
ops!(LdOp { Lb = "lb", Lh = "lh", Lw = "lw", Lbu = "lbu", Lhu = "lhu" });
ops!(StOp { Sb = "sb", Sh = "sh", Sw = "sw" });
ops!(IOp { Addi = "addi", Slti = "slti", Sltiu = "sltiu", Xori = "xori", Ori = "ori", Andi = "andi" });
ops!(ShOp { Slli = "slli", Srli = "srli", Srai = "srai" });
ops!(CsrOp { Rw = "rw", Rs = "rs", Rc = "rc" });
ops!(ROp {
    Add = "add", Sub = "sub", Sll = "sll", Slt = "slt", Sltu = "sltu", Xor = "xor", Srl = "srl",
    Sra = "sra", Or = "or", And = "and", Mul = "mul", Mulh = "mulh", Mulhsu = "mulhsu",
    Mulhu = "mulhu", Div = "div", Divu = "divu", Rem = "rem", Remu = "remu",
});

impl LdOp {
    /// The access width in bytes.
    pub fn width(self) -> u32 {
        match self {
            LdOp::Lb | LdOp::Lbu => 1,
            LdOp::Lh | LdOp::Lhu => 2,
            LdOp::Lw => 4,
        }
    }
}

impl StOp {
    /// The access width in bytes.
    pub fn width(self) -> u32 {
        match self {
            StOp::Sb => 1,
            StOp::Sh => 2,
            StOp::Sw => 4,
        }
    }
}

/// The source of a CSR instruction: `CsrSrc` in `Isa.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CsrSrc {
    /// `csrrw`, `csrrs`, `csrrc`: register `rs1`.
    Reg(Reg),
    /// `csrrwi`, `csrrsi`, `csrrci`: the 5-bit unsigned immediate in the `rs1` field.
    Imm(Imm),
}

impl CsrOp {
    /// The instruction writes the CSR (`CsrOp.writes`): the encoding decides, not the value.
    /// `csrrw` and `csrrwi` always; `csrrs` and `csrrc` unless `rs1` is x0; `csrrsi` and `csrrci`
    /// unless the immediate is 0.
    pub fn writes(self, src: CsrSrc) -> bool {
        match (self, src) {
            (CsrOp::Rw, _) => true,
            (_, CsrSrc::Reg(rs1)) => rs1.0 != 0,
            (_, CsrSrc::Imm(u)) => u.value != 0,
        }
    }

    /// The instruction reads the CSR (`CsrOp.reads`): `csrrs`, `csrrc` and their immediate forms
    /// always; `csrrw` and `csrrwi` unless `rd` is x0.
    pub fn reads(self, rd: Reg) -> bool {
        self != CsrOp::Rw || rd.0 != 0
    }
}

/// An immediate as the Lean model has it: a `BitVec bits`, kept as the raw
/// unsigned field value. `signed()` is the sign-extended value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Imm {
    pub value: u32,
    pub bits: u8,
}

impl Imm {
    /// `BitVec.ofNat bits value`: the value modulo `2^bits`.
    pub fn new(value: u32, bits: u8) -> Imm {
        debug_assert!((1..=32).contains(&bits));
        let mask = if bits == 32 {
            u32::MAX
        } else {
            (1u32 << bits) - 1
        };
        Imm {
            value: value & mask,
            bits,
        }
    }

    pub fn signed(self) -> i32 {
        let shift = 32 - u32::from(self.bits);
        ((self.value << shift) as i32) >> shift
    }

    /// `BitVec.signExtend to`, for `to >= bits`.
    pub fn sign_extend(self, to: u8) -> Imm {
        debug_assert!(to >= self.bits);
        Imm::new(self.signed() as u32, to)
    }

    /// `BitVec.setWidth to`, for `to >= bits`: zero extension.
    pub fn zero_extend(self, to: u8) -> Imm {
        debug_assert!(to >= self.bits);
        Imm {
            value: self.value,
            bits: to,
        }
    }

    /// The Lean literal as `repr` prints it, e.g. `0x018#13`.
    pub fn lean(self) -> String {
        format!(
            "0x{:0w$x}#{}",
            self.value,
            self.bits,
            w = (self.bits as usize).div_ceil(4)
        )
    }
}

/// A 32-bit instruction: `Instr` in `Isa.lean`. A compressed instruction expands
/// to one of these (`CInstr::expand`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instr {
    Lui(Reg, Imm),
    Auipc(Reg, Imm),
    Jal(Reg, Imm),
    Jalr(Reg, Reg, Imm),
    /// `Branch(op, rs1, rs2, off)`
    Branch(BrOp, Reg, Reg, Imm),
    /// `Load(op, rd, rs1, off)`
    Load(LdOp, Reg, Reg, Imm),
    /// `Store(op, rs1, rs2, off)`: the base is `rs1`, the value `rs2`.
    Store(StOp, Reg, Reg, Imm),
    IOp(IOp, Reg, Reg, Imm),
    Shift(ShOp, Reg, Reg, Imm),
    ROp(ROp, Reg, Reg, Reg),
    /// `Csr(op, rd, src, csr)`: `csrr{w,s,c}[i] rd, csr, src` (unit U19a); `csr` is the 12-bit
    /// CSR number.
    Csr(CsrOp, Reg, CsrSrc, Imm),
}

/// A compressed instruction: `CInstr` in `Compressed.lean`. Registers are full
/// indices (the 3-bit fields are already mapped to x8 to x15).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CInstr {
    Addi4spn(Reg, Imm),
    Lw(Reg, Reg, Imm),
    Sw(Reg, Reg, Imm),
    /// C.NOP when `rd` is x0.
    Addi(Reg, Imm),
    Jal(Imm),
    Li(Reg, Imm),
    Addi16sp(Imm),
    /// `imm` is bits 17 to 12 of the value.
    Lui(Reg, Imm),
    Srli(Reg, Imm),
    Srai(Reg, Imm),
    Andi(Reg, Imm),
    Sub(Reg, Reg),
    Xor(Reg, Reg),
    Or(Reg, Reg),
    And(Reg, Reg),
    J(Imm),
    Beqz(Reg, Imm),
    Bnez(Reg, Imm),
    Slli(Reg, Imm),
    Lwsp(Reg, Imm),
    Jr(Reg),
    Mv(Reg, Reg),
    Jalr(Reg),
    Add(Reg, Reg),
    Swsp(Reg, Imm),
}

/// An instruction with its length in bytes (2 or 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decoded {
    pub instr: Instr,
    pub len: u8,
}

/// Bits `lo .. lo+len-1` of a word or parcel.
fn bits(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1u32 << len) - 1)
}

fn reg(w: u32, lo: u32) -> Reg {
    Reg(bits(w, lo, 5) as u8)
}

/// A 3-bit register field: x8 to x15.
fn reg3(h: u32, lo: u32) -> Reg {
    Reg(8 + bits(h, lo, 3) as u8)
}

// The immediates of the 32-bit forms, assembled with the Lean arithmetic.
fn imm_i(w: u32) -> Imm {
    Imm::new(bits(w, 20, 12), 12)
}
fn imm_s(w: u32) -> Imm {
    Imm::new(bits(w, 7, 5) + bits(w, 25, 7) * 32, 12)
}
fn imm_b(w: u32) -> Imm {
    Imm::new(
        bits(w, 8, 4) * 2 + bits(w, 25, 6) * 32 + bits(w, 7, 1) * 2048 + bits(w, 31, 1) * 4096,
        13,
    )
}
fn imm_u(w: u32) -> Imm {
    Imm::new(bits(w, 12, 20), 20)
}
fn imm_j(w: u32) -> Imm {
    Imm::new(
        bits(w, 21, 10) * 2
            + bits(w, 20, 1) * 2048
            + bits(w, 12, 8) * 4096
            + bits(w, 31, 1) * 1_048_576,
        21,
    )
}

fn decode_r(f7: u32, f3: u32) -> Option<ROp> {
    use ROp::*;
    Some(match (f7, f3) {
        (0x00, 0) => Add,
        (0x20, 0) => Sub,
        (0x00, 1) => Sll,
        (0x00, 2) => Slt,
        (0x00, 3) => Sltu,
        (0x00, 4) => Xor,
        (0x00, 5) => Srl,
        (0x20, 5) => Sra,
        (0x00, 6) => Or,
        (0x00, 7) => And,
        (0x01, 0) => Mul,
        (0x01, 1) => Mulh,
        (0x01, 2) => Mulhsu,
        (0x01, 3) => Mulhu,
        (0x01, 4) => Div,
        (0x01, 5) => Divu,
        (0x01, 6) => Rem,
        (0x01, 7) => Remu,
        _ => return None,
    })
}

/// Decode a 32-bit instruction word; `None` for anything outside the profile.
pub fn decode(w: u32) -> Option<Instr> {
    let opc = bits(w, 0, 7);
    let rd = reg(w, 7);
    let f3 = bits(w, 12, 3);
    let rs1 = reg(w, 15);
    let rs2 = reg(w, 20);
    let f7 = bits(w, 25, 7);
    // the shift amount; bit 25 belongs to `f7`, so a shift by 32 or more does not decode
    let sh = Imm::new(bits(w, 20, 5), 5);
    Some(match opc {
        0x37 => Instr::Lui(rd, imm_u(w)),
        0x17 => Instr::Auipc(rd, imm_u(w)),
        0x6f => Instr::Jal(rd, imm_j(w)),
        0x67 if f3 == 0 => Instr::Jalr(rd, rs1, imm_i(w)),
        0x63 => {
            let op = match f3 {
                0 => BrOp::Beq,
                1 => BrOp::Bne,
                4 => BrOp::Blt,
                5 => BrOp::Bge,
                6 => BrOp::Bltu,
                7 => BrOp::Bgeu,
                _ => return None,
            };
            Instr::Branch(op, rs1, rs2, imm_b(w))
        }
        0x03 => {
            let op = match f3 {
                0 => LdOp::Lb,
                1 => LdOp::Lh,
                2 => LdOp::Lw,
                4 => LdOp::Lbu,
                5 => LdOp::Lhu,
                _ => return None,
            };
            Instr::Load(op, rd, rs1, imm_i(w))
        }
        0x23 => {
            let op = match f3 {
                0 => StOp::Sb,
                1 => StOp::Sh,
                2 => StOp::Sw,
                _ => return None,
            };
            Instr::Store(op, rs1, rs2, imm_s(w))
        }
        0x13 => match f3 {
            0 => Instr::IOp(IOp::Addi, rd, rs1, imm_i(w)),
            2 => Instr::IOp(IOp::Slti, rd, rs1, imm_i(w)),
            3 => Instr::IOp(IOp::Sltiu, rd, rs1, imm_i(w)),
            4 => Instr::IOp(IOp::Xori, rd, rs1, imm_i(w)),
            6 => Instr::IOp(IOp::Ori, rd, rs1, imm_i(w)),
            7 => Instr::IOp(IOp::Andi, rd, rs1, imm_i(w)),
            1 if f7 == 0x00 => Instr::Shift(ShOp::Slli, rd, rs1, sh),
            5 if f7 == 0x00 => Instr::Shift(ShOp::Srli, rd, rs1, sh),
            5 if f7 == 0x20 => Instr::Shift(ShOp::Srai, rd, rs1, sh),
            _ => return None,
        },
        0x33 => Instr::ROp(decode_r(f7, f3)?, rd, rs1, rs2),
        0x73 => {
            // the CSR number is bits 31..20, the field `imm_i` reads; the immediate forms read
            // the `rs1` field as a 5-bit unsigned value
            let uimm = CsrSrc::Imm(Imm::new(bits(w, 15, 5), 5));
            let (op, src) = match f3 {
                1 => (CsrOp::Rw, CsrSrc::Reg(rs1)),
                2 => (CsrOp::Rs, CsrSrc::Reg(rs1)),
                3 => (CsrOp::Rc, CsrSrc::Reg(rs1)),
                5 => (CsrOp::Rw, uimm),
                6 => (CsrOp::Rs, uimm),
                7 => (CsrOp::Rc, uimm),
                _ => return None,
            };
            Instr::Csr(op, rd, src, imm_i(w))
        }
        _ => return None,
    })
}

// The immediates of the compressed forms, assembled with the Lean arithmetic.

/// The CI immediate: bit 5 at bit 12, bits 4:0 at bits 6:2.
fn cimm6(h: u32) -> Imm {
    Imm::new(bits(h, 2, 5) + bits(h, 12, 1) * 32, 6)
}
/// nzuimm[5:4|9:6|2|3] at bits 12:5.
fn imm_addi4spn(h: u32) -> Imm {
    Imm::new(
        bits(h, 11, 2) * 16 + bits(h, 7, 4) * 64 + bits(h, 6, 1) * 4 + bits(h, 5, 1) * 8,
        10,
    )
}
/// offset[5:3] at bits 12:10, offset[2|6] at bits 6:5.
fn imm_clw(h: u32) -> Imm {
    Imm::new(
        bits(h, 10, 3) * 8 + bits(h, 6, 1) * 4 + bits(h, 5, 1) * 64,
        7,
    )
}
/// offset[11|4|9:8|10|6|7|3:1|5] at bits 12:2.
fn imm_cj(h: u32) -> Imm {
    Imm::new(
        bits(h, 12, 1) * 2048
            + bits(h, 11, 1) * 16
            + bits(h, 9, 2) * 256
            + bits(h, 8, 1) * 1024
            + bits(h, 7, 1) * 64
            + bits(h, 6, 1) * 128
            + bits(h, 3, 3) * 2
            + bits(h, 2, 1) * 32,
        12,
    )
}
/// nzimm[9] at bit 12, nzimm[4|6|8:7|5] at bits 6:2.
fn imm_addi16sp(h: u32) -> Imm {
    Imm::new(
        bits(h, 12, 1) * 512
            + bits(h, 6, 1) * 16
            + bits(h, 5, 1) * 64
            + bits(h, 3, 2) * 128
            + bits(h, 2, 1) * 32,
        10,
    )
}
/// offset[5] at bit 12, offset[4:2|7:6] at bits 6:2.
fn imm_lwsp(h: u32) -> Imm {
    Imm::new(
        bits(h, 12, 1) * 32 + bits(h, 4, 3) * 4 + bits(h, 2, 2) * 64,
        8,
    )
}
/// offset[5:2|7:6] at bits 12:7.
fn imm_swsp(h: u32) -> Imm {
    Imm::new(bits(h, 9, 4) * 4 + bits(h, 7, 2) * 64, 8)
}
/// offset[8|4:3] at bits 12:10, offset[7:6|2:1|5] at bits 6:2.
fn imm_cb(h: u32) -> Imm {
    Imm::new(
        bits(h, 12, 1) * 256
            + bits(h, 10, 2) * 8
            + bits(h, 5, 2) * 64
            + bits(h, 3, 2) * 2
            + bits(h, 2, 1) * 32,
        9,
    )
}

/// Quadrant 0 (`op = 00`).
fn decode_c0(h: u32) -> Option<CInstr> {
    match bits(h, 13, 3) {
        // nzuimm = 0 is reserved; the all-zero parcel is the defined illegal instruction
        0 => (imm_addi4spn(h).value != 0).then(|| CInstr::Addi4spn(reg3(h, 2), imm_addi4spn(h))),
        2 => Some(CInstr::Lw(reg3(h, 2), reg3(h, 7), imm_clw(h))),
        6 => Some(CInstr::Sw(reg3(h, 7), reg3(h, 2), imm_clw(h))),
        _ => None,
    }
}

/// The arithmetic group of quadrant 1 (`funct3 = 100`).
fn decode_c_alu(h: u32) -> Option<CInstr> {
    let rd = reg3(h, 7);
    // a shift amount of 32 or more (bit 12) is designated for custom extensions
    let sh = Imm::new(bits(h, 2, 5), 5);
    let bit12 = bits(h, 12, 1);
    match bits(h, 10, 2) {
        0 => (bit12 == 0).then_some(CInstr::Srli(rd, sh)),
        1 => (bit12 == 0).then_some(CInstr::Srai(rd, sh)),
        2 => Some(CInstr::Andi(rd, cimm6(h))),
        _ => {
            if bit12 != 0 {
                return None;
            }
            let rs2 = reg3(h, 2);
            Some(match bits(h, 5, 2) {
                0 => CInstr::Sub(rd, rs2),
                1 => CInstr::Xor(rd, rs2),
                2 => CInstr::Or(rd, rs2),
                _ => CInstr::And(rd, rs2),
            })
        }
    }
}

/// Quadrant 1 (`op = 01`).
fn decode_c1(h: u32) -> Option<CInstr> {
    let rd = reg(h, 7);
    match bits(h, 13, 3) {
        0 => Some(CInstr::Addi(rd, cimm6(h))),
        1 => Some(CInstr::Jal(imm_cj(h))),
        2 => Some(CInstr::Li(rd, cimm6(h))),
        3 => {
            if rd == Reg(2) {
                (imm_addi16sp(h).value != 0).then(|| CInstr::Addi16sp(imm_addi16sp(h)))
            } else {
                (cimm6(h).value != 0).then(|| CInstr::Lui(rd, cimm6(h)))
            }
        }
        4 => decode_c_alu(h),
        5 => Some(CInstr::J(imm_cj(h))),
        6 => Some(CInstr::Beqz(reg3(h, 7), imm_cb(h))),
        _ => Some(CInstr::Bnez(reg3(h, 7), imm_cb(h))),
    }
}

/// Quadrant 2 (`op = 10`).
fn decode_c2(h: u32) -> Option<CInstr> {
    let rd = reg(h, 7);
    let rs2 = reg(h, 2);
    let bit12 = bits(h, 12, 1);
    match bits(h, 13, 3) {
        0 => (bit12 == 0).then(|| CInstr::Slli(rd, Imm::new(bits(h, 2, 5), 5))),
        2 => (rd != Reg(0)).then(|| CInstr::Lwsp(rd, imm_lwsp(h))),
        4 => {
            if bit12 == 0 {
                if rs2 == Reg(0) {
                    (rd != Reg(0)).then_some(CInstr::Jr(rd))
                } else {
                    Some(CInstr::Mv(rd, rs2))
                }
            } else if rs2 == Reg(0) {
                // rs2 = x0 and rs1 = x0 is C.EBREAK
                (rd != Reg(0)).then_some(CInstr::Jalr(rd))
            } else {
                Some(CInstr::Add(rd, rs2))
            }
        }
        6 => Some(CInstr::Swsp(rs2, imm_swsp(h))),
        _ => None,
    }
}

/// Decode a 16-bit parcel whose low two bits are not `11`.
pub fn decode_c(h: u16) -> Option<CInstr> {
    let h = u32::from(h);
    match bits(h, 0, 2) {
        0 => decode_c0(h),
        1 => decode_c1(h),
        2 => decode_c2(h),
        _ => None,
    }
}

impl CInstr {
    /// The base instruction a compressed instruction expands to. The expansion is
    /// not the whole meaning: the link value of C.JAL and C.JALR is pc + 2.
    pub fn expand(&self) -> Instr {
        let (x0, x1, x2) = (Reg(0), Reg(1), Reg(2));
        match *self {
            CInstr::Addi4spn(rd, i) => Instr::IOp(IOp::Addi, rd, x2, i.zero_extend(12)),
            CInstr::Lw(rd, rs1, i) => Instr::Load(LdOp::Lw, rd, rs1, i.zero_extend(12)),
            CInstr::Sw(rs1, rs2, i) => Instr::Store(StOp::Sw, rs1, rs2, i.zero_extend(12)),
            CInstr::Addi(rd, i) => Instr::IOp(IOp::Addi, rd, rd, i.sign_extend(12)),
            CInstr::Jal(off) => Instr::Jal(x1, off.sign_extend(21)),
            CInstr::Li(rd, i) => Instr::IOp(IOp::Addi, rd, x0, i.sign_extend(12)),
            CInstr::Addi16sp(i) => Instr::IOp(IOp::Addi, x2, x2, i.sign_extend(12)),
            CInstr::Lui(rd, i) => Instr::Lui(rd, i.sign_extend(20)),
            CInstr::Srli(rd, sh) => Instr::Shift(ShOp::Srli, rd, rd, sh),
            CInstr::Srai(rd, sh) => Instr::Shift(ShOp::Srai, rd, rd, sh),
            CInstr::Andi(rd, i) => Instr::IOp(IOp::Andi, rd, rd, i.sign_extend(12)),
            CInstr::Sub(rd, rs2) => Instr::ROp(ROp::Sub, rd, rd, rs2),
            CInstr::Xor(rd, rs2) => Instr::ROp(ROp::Xor, rd, rd, rs2),
            CInstr::Or(rd, rs2) => Instr::ROp(ROp::Or, rd, rd, rs2),
            CInstr::And(rd, rs2) => Instr::ROp(ROp::And, rd, rd, rs2),
            CInstr::J(off) => Instr::Jal(x0, off.sign_extend(21)),
            CInstr::Beqz(rs1, off) => Instr::Branch(BrOp::Beq, rs1, x0, off.sign_extend(13)),
            CInstr::Bnez(rs1, off) => Instr::Branch(BrOp::Bne, rs1, x0, off.sign_extend(13)),
            CInstr::Slli(rd, sh) => Instr::Shift(ShOp::Slli, rd, rd, sh),
            CInstr::Lwsp(rd, i) => Instr::Load(LdOp::Lw, rd, x2, i.zero_extend(12)),
            CInstr::Jr(rs1) => Instr::Jalr(x0, rs1, Imm::new(0, 12)),
            CInstr::Mv(rd, rs2) => Instr::ROp(ROp::Add, rd, x0, rs2),
            CInstr::Jalr(rs1) => Instr::Jalr(x1, rs1, Imm::new(0, 12)),
            CInstr::Add(rd, rs2) => Instr::ROp(ROp::Add, rd, rd, rs2),
            CInstr::Swsp(rs2, i) => Instr::Store(StOp::Sw, x2, rs2, i.zero_extend(12)),
        }
    }

    /// The term `Compressed.lean` writes for this instruction, as the differential
    /// test renders it (numeric registers, `repr`'s bit-vector literals).
    pub fn lean(&self) -> String {
        match *self {
            CInstr::Addi4spn(rd, i) => format!(".addi4spn {} {}", rd.0, i.lean()),
            CInstr::Lw(rd, rs1, i) => format!(".lw {} {} {}", rd.0, rs1.0, i.lean()),
            CInstr::Sw(rs1, rs2, i) => format!(".sw {} {} {}", rs1.0, rs2.0, i.lean()),
            CInstr::Addi(rd, i) => format!(".addi {} {}", rd.0, i.lean()),
            CInstr::Jal(i) => format!(".jal {}", i.lean()),
            CInstr::Li(rd, i) => format!(".li {} {}", rd.0, i.lean()),
            CInstr::Addi16sp(i) => format!(".addi16sp {}", i.lean()),
            CInstr::Lui(rd, i) => format!(".lui {} {}", rd.0, i.lean()),
            CInstr::Srli(rd, i) => format!(".srli {} {}", rd.0, i.lean()),
            CInstr::Srai(rd, i) => format!(".srai {} {}", rd.0, i.lean()),
            CInstr::Andi(rd, i) => format!(".andi {} {}", rd.0, i.lean()),
            CInstr::Sub(rd, rs2) => format!(".sub {} {}", rd.0, rs2.0),
            CInstr::Xor(rd, rs2) => format!(".xor {} {}", rd.0, rs2.0),
            CInstr::Or(rd, rs2) => format!(".or {} {}", rd.0, rs2.0),
            CInstr::And(rd, rs2) => format!(".and {} {}", rd.0, rs2.0),
            CInstr::J(i) => format!(".j {}", i.lean()),
            CInstr::Beqz(rs1, i) => format!(".beqz {} {}", rs1.0, i.lean()),
            CInstr::Bnez(rs1, i) => format!(".bnez {} {}", rs1.0, i.lean()),
            CInstr::Slli(rd, i) => format!(".slli {} {}", rd.0, i.lean()),
            CInstr::Lwsp(rd, i) => format!(".lwsp {} {}", rd.0, i.lean()),
            CInstr::Jr(rs1) => format!(".jr {}", rs1.0),
            CInstr::Mv(rd, rs2) => format!(".mv {} {}", rd.0, rs2.0),
            CInstr::Jalr(rs1) => format!(".jalr {}", rs1.0),
            CInstr::Add(rd, rs2) => format!(".add {} {}", rd.0, rs2.0),
            CInstr::Swsp(rs2, i) => format!(".swsp {} {}", rs2.0, i.lean()),
        }
    }
}

/// The instruction that starts with parcel `lo`, with `hi` the parcel after it
/// (`None` past the end of the code). Low bits other than `11`: a compressed
/// instruction. `11` with bits 4:2 other than `111`: a 32-bit instruction. Longer
/// encodings are not in the profile.
pub fn decode_at(lo: u16, hi: Option<u16>) -> Option<Decoded> {
    let l = u32::from(lo);
    if bits(l, 0, 2) != 3 {
        decode_c(lo).map(|c| Decoded {
            instr: c.expand(),
            len: 2,
        })
    } else if bits(l, 2, 3) == 7 {
        None
    } else {
        let hi = u32::from(hi?);
        decode(hi << 16 | l).map(|instr| Decoded { instr, len: 4 })
    }
}

impl Instr {
    /// The term `Isa.lean` writes for this instruction, as the differential test
    /// renders it (numeric registers, `repr`'s bit-vector literals).
    pub fn lean(&self) -> String {
        match *self {
            Instr::Lui(rd, i) => format!(".lui {} {}", rd.0, i.lean()),
            Instr::Auipc(rd, i) => format!(".auipc {} {}", rd.0, i.lean()),
            Instr::Jal(rd, i) => format!(".jal {} {}", rd.0, i.lean()),
            Instr::Jalr(rd, rs1, i) => format!(".jalr {} {} {}", rd.0, rs1.0, i.lean()),
            Instr::Branch(op, a, b, i) => {
                format!(".branch .{} {} {} {}", op.mnemonic(), a.0, b.0, i.lean())
            }
            Instr::Load(op, rd, rs1, i) => {
                format!(".load .{} {} {} {}", op.mnemonic(), rd.0, rs1.0, i.lean())
            }
            Instr::Store(op, a, b, i) => {
                format!(".store .{} {} {} {}", op.mnemonic(), a.0, b.0, i.lean())
            }
            Instr::IOp(op, rd, rs1, i) => {
                format!(".iop .{} {} {} {}", op.mnemonic(), rd.0, rs1.0, i.lean())
            }
            Instr::Shift(op, rd, rs1, i) => {
                format!(".shift .{} {} {} {}", op.mnemonic(), rd.0, rs1.0, i.lean())
            }
            Instr::ROp(op, rd, a, b) => format!(".rop .{} {} {} {}", op.mnemonic(), rd.0, a.0, b.0),
            Instr::Csr(op, rd, src, c) => {
                let src = match src {
                    CsrSrc::Reg(r) => format!("(.reg {})", r.0),
                    CsrSrc::Imm(i) => format!("(.imm {})", i.lean()),
                };
                format!(".csr .{} {} {src} {}", op.mnemonic(), rd.0, c.lean())
            }
        }
    }

    /// Assembly in llvm-objdump's `-M no-aliases` syntax, with branch and jump
    /// targets as absolute addresses (given the instruction's address).
    pub fn asm(&self, pc: u32) -> String {
        self.fmt_asm(|i| format!("0x{:x}", pc.wrapping_add(i.signed() as u32)))
    }

    /// The same, with branch and jump offsets as signed decimals: what
    /// `llvm-mc --disassemble -M no-aliases` prints.
    pub fn asm_rel(&self) -> String {
        self.fmt_asm(|i| i.signed().to_string())
    }

    fn fmt_asm(&self, tgt: impl Fn(Imm) -> String) -> String {
        match *self {
            Instr::Lui(rd, i) => format!("lui {rd}, {}", i.value),
            Instr::Auipc(rd, i) => format!("auipc {rd}, {}", i.value),
            Instr::Jal(rd, i) => format!("jal {rd}, {}", tgt(i)),
            Instr::Jalr(rd, rs1, i) => format!("jalr {rd}, {}({rs1})", i.signed()),
            Instr::Branch(op, a, b, i) => format!("{} {a}, {b}, {}", op.mnemonic(), tgt(i)),
            Instr::Load(op, rd, rs1, i) => format!("{} {rd}, {}({rs1})", op.mnemonic(), i.signed()),
            Instr::Store(op, a, b, i) => format!("{} {b}, {}({a})", op.mnemonic(), i.signed()),
            Instr::IOp(op, rd, rs1, i) => format!("{} {rd}, {rs1}, {}", op.mnemonic(), i.signed()),
            Instr::Shift(op, rd, rs1, i) => format!("{} {rd}, {rs1}, {}", op.mnemonic(), i.value),
            Instr::ROp(op, rd, a, b) => format!("{} {rd}, {a}, {b}", op.mnemonic()),
            // the CSR as a hexadecimal number: the names differ between assemblers
            Instr::Csr(op, rd, src, c) => {
                let m = match op {
                    CsrOp::Rw => "csrrw",
                    CsrOp::Rs => "csrrs",
                    CsrOp::Rc => "csrrc",
                };
                match src {
                    CsrSrc::Reg(r) => format!("{m} {rd}, {:#x}, {r}", c.value),
                    CsrSrc::Imm(i) => format!("{m}i {rd}, {:#x}, {}", c.value, i.value),
                }
            }
        }
    }
}
