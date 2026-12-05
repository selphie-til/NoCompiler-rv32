import NoCompiler.RV32.Isa

/-
The compressed instructions of RV32 (Zca, which is all of C without F and D), and
instruction fetch over 16-bit parcels.

Source: the RISC-V unprivileged ISA manual, src/unpriv/zca.adoc and the field
diagrams rvc-instr-quad{0,1,2}.edn and c-*.edn, at tag
riscv-isa-release-bbc8ddc-2026-12-02.

Part of the trusted base. Compared with llvm-mc on every 16-bit parcel by
scripts/rv32/check-decode.py.

A compressed instruction is decoded to `CInstr` and then expanded to the base
instruction the manual names. The expansion is not the whole meaning: the link
value of C.JAL and C.JALR is pc + 2, so `decodeAt` returns the length with the
instruction and `exec` (Machine.lean) uses it.

HINT code points decode to the computational instruction with the same bits,
which changes no state. Reserved and custom code points give `none`, as do
C.EBREAK, the all-zero parcel, the floating-point loads and stores, and the code
points Zcb, Zcmp and Zcmt use.
-/
namespace NoCompiler.RV32

/-- A compressed instruction. Registers are full indices (the 3-bit fields already
    mapped to x8 to x15); immediates are the offsets and constants in bytes or
    units as the base instruction takes them, before extension. -/
inductive CInstr
  | addi4spn (rd : Reg) (nzuimm : BitVec 10)
  | lw (rd rs1 : Reg) (uimm : BitVec 7)
  | sw (rs1 rs2 : Reg) (uimm : BitVec 7)
  /-- C.NOP when `rd` is x0. -/
  | addi (rd : Reg) (imm : BitVec 6)
  | jal (off : BitVec 12)
  | li (rd : Reg) (imm : BitVec 6)
  | addi16sp (nzimm : BitVec 10)
  /-- `imm` is bits 17 to 12 of the value. -/
  | lui (rd : Reg) (imm : BitVec 6)
  | srli (rd : Reg) (shamt : BitVec 5)
  | srai (rd : Reg) (shamt : BitVec 5)
  | andi (rd : Reg) (imm : BitVec 6)
  | sub (rd rs2 : Reg)
  | xor (rd rs2 : Reg)
  | or (rd rs2 : Reg)
  | and (rd rs2 : Reg)
  | j (off : BitVec 12)
  | beqz (rs1 : Reg) (off : BitVec 9)
  | bnez (rs1 : Reg) (off : BitVec 9)
  | slli (rd : Reg) (shamt : BitVec 5)
  | lwsp (rd : Reg) (uimm : BitVec 8)
  | jr (rs1 : Reg)
  | mv (rd rs2 : Reg)
  | jalr (rs1 : Reg)
  | add (rd rs2 : Reg)
  | swsp (rs2 : Reg) (uimm : BitVec 8)
  deriving DecidableEq, Repr

/-- Bits `lo .. lo+len-1` of a parcel. -/
@[inline] def cbits (h : Half) (lo len : Nat) : Nat := (h.toNat >>> lo) % 2 ^ len

/-- A 5-bit register field. -/
@[inline] def cregAt (h : Half) (lo : Nat) : Reg := ⟨cbits h lo 5, Nat.mod_lt _ (by decide)⟩

/-- A 3-bit register field: x8 to x15. -/
@[inline] def cregAt' (h : Half) (lo : Nat) : Reg :=
  ⟨8 + cbits h lo 3, by have := Nat.mod_lt (h.toNat >>> lo) (show 0 < 2 ^ 3 by decide)
                        unfold cbits; omega⟩

/-- The CI immediate: bit 5 at bit 12, bits 4:0 at bits 6:2. -/
def cimm6 (h : Half) : BitVec 6 := BitVec.ofNat 6 (cbits h 2 5 + cbits h 12 1 * 32)

/-- nzuimm[5:4|9:6|2|3] at bits 12:5. -/
def immAddi4spn (h : Half) : BitVec 10 :=
  BitVec.ofNat 10 (cbits h 11 2 * 16 + cbits h 7 4 * 64 + cbits h 6 1 * 4 + cbits h 5 1 * 8)

/-- offset[5:3] at bits 12:10, offset[2|6] at bits 6:5. -/
def immClw (h : Half) : BitVec 7 :=
  BitVec.ofNat 7 (cbits h 10 3 * 8 + cbits h 6 1 * 4 + cbits h 5 1 * 64)

/-- offset[11|4|9:8|10|6|7|3:1|5] at bits 12:2. -/
def immCj (h : Half) : BitVec 12 :=
  BitVec.ofNat 12 (cbits h 12 1 * 2048 + cbits h 11 1 * 16 + cbits h 9 2 * 256 +
    cbits h 8 1 * 1024 + cbits h 7 1 * 64 + cbits h 6 1 * 128 + cbits h 3 3 * 2 + cbits h 2 1 * 32)

/-- nzimm[9] at bit 12, nzimm[4|6|8:7|5] at bits 6:2. -/
def immAddi16sp (h : Half) : BitVec 10 :=
  BitVec.ofNat 10 (cbits h 12 1 * 512 + cbits h 6 1 * 16 + cbits h 5 1 * 64 +
    cbits h 3 2 * 128 + cbits h 2 1 * 32)

/-- offset[5] at bit 12, offset[4:2|7:6] at bits 6:2. -/
def immLwsp (h : Half) : BitVec 8 :=
  BitVec.ofNat 8 (cbits h 12 1 * 32 + cbits h 4 3 * 4 + cbits h 2 2 * 64)

/-- offset[5:2|7:6] at bits 12:7. -/
def immSwsp (h : Half) : BitVec 8 :=
  BitVec.ofNat 8 (cbits h 9 4 * 4 + cbits h 7 2 * 64)

/-- offset[8|4:3] at bits 12:10, offset[7:6|2:1|5] at bits 6:2. -/
def immCb (h : Half) : BitVec 9 :=
  BitVec.ofNat 9 (cbits h 12 1 * 256 + cbits h 10 2 * 8 + cbits h 5 2 * 64 +
    cbits h 3 2 * 2 + cbits h 2 1 * 32)

/-- Quadrant 0 (`op = 00`). -/
def decodeC0 (h : Half) : Option CInstr :=
  match cbits h 13 3 with
  -- nzuimm = 0 is reserved; the all-zero parcel is the defined illegal instruction
  | 0 => if immAddi4spn h = 0 then none else some (.addi4spn (cregAt' h 2) (immAddi4spn h))
  | 2 => some (.lw (cregAt' h 2) (cregAt' h 7) (immClw h))
  | 6 => some (.sw (cregAt' h 7) (cregAt' h 2) (immClw h))
  | _ => none

/-- The arithmetic group of quadrant 1 (`funct3 = 100`). -/
def decodeCAlu (h : Half) : Option CInstr :=
  let rd := cregAt' h 7
  -- a shift amount of 32 or more (bit 12) is designated for custom extensions
  let sh := BitVec.ofNat 5 (cbits h 2 5)
  match cbits h 10 2 with
  | 0 => if cbits h 12 1 = 0 then some (.srli rd sh) else none
  | 1 => if cbits h 12 1 = 0 then some (.srai rd sh) else none
  | 2 => some (.andi rd (cimm6 h))
  | _ =>
    if cbits h 12 1 = 0 then
      let rs2 := cregAt' h 2
      match cbits h 5 2 with
      | 0 => some (.sub rd rs2)
      | 1 => some (.xor rd rs2)
      | 2 => some (.or rd rs2)
      | _ => some (.and rd rs2)
    else none

/-- Quadrant 1 (`op = 01`). -/
def decodeC1 (h : Half) : Option CInstr :=
  let rd := cregAt h 7
  match cbits h 13 3 with
  | 0 => some (.addi rd (cimm6 h))
  | 1 => some (.jal (immCj h))
  | 2 => some (.li rd (cimm6 h))
  | 3 =>
    if rd = 2 then
      if immAddi16sp h = 0 then none else some (.addi16sp (immAddi16sp h))
    else if cimm6 h = 0 then none else some (.lui rd (cimm6 h))
  | 4 => decodeCAlu h
  | 5 => some (.j (immCj h))
  | 6 => some (.beqz (cregAt' h 7) (immCb h))
  | _ => some (.bnez (cregAt' h 7) (immCb h))

/-- Quadrant 2 (`op = 10`). -/
def decodeC2 (h : Half) : Option CInstr :=
  let rd := cregAt h 7
  let rs2 := cregAt h 2
  match cbits h 13 3 with
  | 0 => if cbits h 12 1 = 0 then some (.slli rd (BitVec.ofNat 5 (cbits h 2 5))) else none
  | 2 => if rd = 0 then none else some (.lwsp rd (immLwsp h))
  | 4 =>
    if cbits h 12 1 = 0 then
      if rs2 = 0 then (if rd = 0 then none else some (.jr rd)) else some (.mv rd rs2)
    else
      -- rs2 = x0 and rs1 = x0 is C.EBREAK
      if rs2 = 0 then (if rd = 0 then none else some (.jalr rd)) else some (.add rd rs2)
  | 6 => some (.swsp rs2 (immSwsp h))
  | _ => none

/-- A 16-bit parcel whose low two bits are not `11`. -/
def decodeC (h : Half) : Option CInstr :=
  match cbits h 0 2 with
  | 0 => decodeC0 h
  | 1 => decodeC1 h
  | 2 => decodeC2 h
  | _ => none

/-- The base instruction a compressed instruction expands to. -/
def CInstr.expand : CInstr → Instr
  | .addi4spn rd i => .iop .addi rd 2 (i.setWidth 12)
  | .lw rd rs1 i => .load .lw rd rs1 (i.setWidth 12)
  | .sw rs1 rs2 i => .store .sw rs1 rs2 (i.setWidth 12)
  | .addi rd i => .iop .addi rd rd (i.signExtend 12)
  | .jal off => .jal 1 (off.signExtend 21)
  | .li rd i => .iop .addi rd 0 (i.signExtend 12)
  | .addi16sp i => .iop .addi 2 2 (i.signExtend 12)
  | .lui rd i => .lui rd (i.signExtend 20)
  | .srli rd sh => .shift .srli rd rd sh
  | .srai rd sh => .shift .srai rd rd sh
  | .andi rd i => .iop .andi rd rd (i.signExtend 12)
  | .sub rd rs2 => .rop .sub rd rd rs2
  | .xor rd rs2 => .rop .xor rd rd rs2
  | .or rd rs2 => .rop .or rd rd rs2
  | .and rd rs2 => .rop .and rd rd rs2
  | .j off => .jal 0 (off.signExtend 21)
  | .beqz rs1 off => .branch .beq rs1 0 (off.signExtend 13)
  | .bnez rs1 off => .branch .bne rs1 0 (off.signExtend 13)
  | .slli rd sh => .shift .slli rd rd sh
  | .lwsp rd i => .load .lw rd 2 (i.setWidth 12)
  | .jr rs1 => .jalr 0 rs1 0
  | .mv rd rs2 => .rop .add rd 0 rs2
  | .jalr rs1 => .jalr 1 rs1 0
  | .add rd rs2 => .rop .add rd rd rs2
  | .swsp rs2 i => .store .sw 2 rs2 (i.setWidth 12)

/-- A decoded instruction with its length in bytes. -/
structure Decoded where
  instr : Instr
  len : Nat
  deriving DecidableEq, Repr

/-- The instruction that starts with parcel `lo`, with `hi` the parcel after it (`none`
    past the end of the code). Low bits other than `11`: a compressed instruction.
    `11` with bits 4:2 other than `111`: a 32-bit instruction. Longer encodings are
    not in the profile. -/
def decodeAt (lo : Half) (hi : Option Half) : Option Decoded :=
  if cbits lo 0 2 ≠ 3 then (decodeC lo).map fun c => ⟨c.expand, 2⟩
  else if cbits lo 2 3 = 7 then none
  else hi.bind fun hi => (decode (hi ++ lo)).map fun i => ⟨i, 4⟩

end NoCompiler.RV32
