/-
nocompiler instruction set for 32-bit RISC-V: RV32IM in user mode (the compressed
instructions are NoCompiler/RV32/Compressed.lean), as an abstract syntax with a
decoder from the 32-bit instruction word. The target is the ESP32-C61
(docs/rv32/phase0.md).

The decoder is part of the trusted base: it is what turns the bytes of a binary
into the instructions a proof talks about. It is compared with llvm-mc by
scripts/rv32/check-decode.py; no property of it is proved.

Not in the profile, so `decode` returns `none` for them and a proof can never
step over one: ECALL, EBREAK, CSR instructions, FENCE, FENCE.I, the A, F, D, V
and Zb extensions, Zcb, Zcmp, Zcmt, and every reserved encoding.

This subtree imports nothing from the RV64 model: `Word` here is `BitVec 32`.
-/
namespace NoCompiler.RV32

abbrev Word := BitVec 32
abbrev Half := BitVec 16
abbrev Byte := BitVec 8

/-- An integer register index, x0 to x31. -/
abbrev Reg := Fin 32

inductive BrOp | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive LdOp | lb | lh | lw | lbu | lhu
  deriving DecidableEq, Repr

inductive StOp | sb | sh | sw
  deriving DecidableEq, Repr

/-- Register-immediate operations with a 12-bit immediate. -/
inductive IOp | addi | slti | sltiu | xori | ori | andi
  deriving DecidableEq, Repr

/-- Shifts by a 5-bit immediate. -/
inductive ShOp | slli | srli | srai
  deriving DecidableEq, Repr

/-- Register-register operations: base and M. -/
inductive ROp
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  deriving DecidableEq, Repr

inductive Instr
  | lui (rd : Reg) (imm : BitVec 20)
  | auipc (rd : Reg) (imm : BitVec 20)
  | jal (rd : Reg) (off : BitVec 21)
  | jalr (rd rs1 : Reg) (off : BitVec 12)
  | branch (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13)
  | load (op : LdOp) (rd rs1 : Reg) (off : BitVec 12)
  | store (op : StOp) (rs1 rs2 : Reg) (off : BitVec 12)
  | iop (op : IOp) (rd rs1 : Reg) (imm : BitVec 12)
  | shift (op : ShOp) (rd rs1 : Reg) (shamt : BitVec 5)
  | rop (op : ROp) (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

/-! ## Decoding the 32-bit forms -/

/-- Bits `lo .. lo+len-1` of an instruction word, as a natural number. -/
@[inline] def bits (w : BitVec 32) (lo len : Nat) : Nat := (w.toNat >>> lo) % 2 ^ len

@[inline] def regAt (w : BitVec 32) (lo : Nat) : Reg := ⟨bits w lo 5, Nat.mod_lt _ (by decide)⟩

def immI (w : BitVec 32) : BitVec 12 := BitVec.ofNat 12 (bits w 20 12)
def immS (w : BitVec 32) : BitVec 12 := BitVec.ofNat 12 (bits w 7 5 + bits w 25 7 * 32)
def immB (w : BitVec 32) : BitVec 13 :=
  BitVec.ofNat 13 (bits w 8 4 * 2 + bits w 25 6 * 32 + bits w 7 1 * 2048 + bits w 31 1 * 4096)
def immU (w : BitVec 32) : BitVec 20 := BitVec.ofNat 20 (bits w 12 20)
def immJ (w : BitVec 32) : BitVec 21 :=
  BitVec.ofNat 21 (bits w 21 10 * 2 + bits w 20 1 * 2048 + bits w 12 8 * 4096 + bits w 31 1 * 1048576)

def decodeR (f7 f3 : Nat) : Option ROp :=
  match f7, f3 with
  | 0x00, 0 => some .add  | 0x20, 0 => some .sub
  | 0x00, 1 => some .sll  | 0x00, 2 => some .slt
  | 0x00, 3 => some .sltu | 0x00, 4 => some .xor
  | 0x00, 5 => some .srl  | 0x20, 5 => some .sra
  | 0x00, 6 => some .or   | 0x00, 7 => some .and
  | 0x01, 0 => some .mul  | 0x01, 1 => some .mulh
  | 0x01, 2 => some .mulhsu | 0x01, 3 => some .mulhu
  | 0x01, 4 => some .div  | 0x01, 5 => some .divu
  | 0x01, 6 => some .rem  | 0x01, 7 => some .remu
  | _, _ => none

/-- A 32-bit instruction word (its low two bits are `11`). -/
def decode (w : BitVec 32) : Option Instr :=
  let opc := bits w 0 7
  let rd := regAt w 7
  let f3 := bits w 12 3
  let rs1 := regAt w 15
  let rs2 := regAt w 20
  let f7 := bits w 25 7
  -- the shift amount; bit 25 belongs to `f7`, so a shift by 32 or more does not decode
  let sh := BitVec.ofNat 5 (bits w 20 5)
  match opc with
  | 0x37 => some (.lui rd (immU w))
  | 0x17 => some (.auipc rd (immU w))
  | 0x6f => some (.jal rd (immJ w))
  | 0x67 => if f3 = 0 then some (.jalr rd rs1 (immI w)) else none
  | 0x63 =>
    match f3 with
    | 0 => some (.branch .beq rs1 rs2 (immB w))
    | 1 => some (.branch .bne rs1 rs2 (immB w))
    | 4 => some (.branch .blt rs1 rs2 (immB w))
    | 5 => some (.branch .bge rs1 rs2 (immB w))
    | 6 => some (.branch .bltu rs1 rs2 (immB w))
    | 7 => some (.branch .bgeu rs1 rs2 (immB w))
    | _ => none
  | 0x03 =>
    match f3 with
    | 0 => some (.load .lb rd rs1 (immI w))
    | 1 => some (.load .lh rd rs1 (immI w))
    | 2 => some (.load .lw rd rs1 (immI w))
    | 4 => some (.load .lbu rd rs1 (immI w))
    | 5 => some (.load .lhu rd rs1 (immI w))
    | _ => none
  | 0x23 =>
    match f3 with
    | 0 => some (.store .sb rs1 rs2 (immS w))
    | 1 => some (.store .sh rs1 rs2 (immS w))
    | 2 => some (.store .sw rs1 rs2 (immS w))
    | _ => none
  | 0x13 =>
    match f3 with
    | 0 => some (.iop .addi rd rs1 (immI w))
    | 2 => some (.iop .slti rd rs1 (immI w))
    | 3 => some (.iop .sltiu rd rs1 (immI w))
    | 4 => some (.iop .xori rd rs1 (immI w))
    | 6 => some (.iop .ori rd rs1 (immI w))
    | 7 => some (.iop .andi rd rs1 (immI w))
    | 1 => if f7 = 0x00 then some (.shift .slli rd rs1 sh) else none
    | 5 =>
      if f7 = 0x00 then some (.shift .srli rd rs1 sh)
      else if f7 = 0x20 then some (.shift .srai rd rs1 sh)
      else none
    | _ => none
  | 0x33 => (decodeR f7 f3).map fun op => .rop op rd rs1 rs2
  | _ => none

end NoCompiler.RV32
