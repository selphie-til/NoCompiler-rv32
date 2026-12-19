import NoCompiler.RV32.Compressed

/-
Machine state of one RV32 hart and what one instruction does to the registers,
the program counter, memory and the control and status registers.

Part of the trusted base. The semantics follow the RISC-V unprivileged ISA
manual (tag riscv-isa-release-bbc8ddc-2026-12-02) for RV32I, M, Zca and Zicsr.
Two choices narrow it, as NoCompiler/Machine.lean does for RV64:

* A misaligned load or store has no successor. The ESP32-C61 may perform it in
  pieces; the profile excludes it, so a proof has to show every access is
  naturally aligned.
* IALIGN is 16, as on a core with C: a jump or taken branch has to go to a
  multiple of 2. Every offset is even and JALR clears bit 0, so from an even pc
  the condition always holds.

(unit U19a) A CSR is a 32-bit value in the state (`State.csr`), one for each of
the 4096 numbers, read and written by the Zicsr instructions as the manual says
and changed by nothing else here: the machine of this file (`HwStep`) keeps a
CSR's value like a register's. On the hardware a CSR changes between
instructions (a counter counts, a trap writes `mepc`), and an access to a
number the hart lacks, or a write to a read-only CSR, traps; `exec` has a
result for every CSR instruction. What a proof may assume of a CSR is what
`Step` gives (RV32/Step.lean): any value after every step, and only the
accesses of the tables `csrRead` and `csrWrite`.

There is no ECALL, no MRET, no WFI and no exit status: those instructions do not
decode. Interrupts, other tasks and DMA are not modelled; what a result assumes
about them is in docs/isa/trust.md.
-/
namespace NoCompiler.RV32

structure State where
  regs : Reg → Word
  pc : Word
  mem : Word → Byte
  /-- (unit U19a) The control and status registers, by number. -/
  csr : BitVec 12 → Word := fun _ => 0

namespace State

/-- Register read; x0 always reads as zero. -/
def reg (s : State) (r : Reg) : Word := if r = 0 then 0 else s.regs r

def upd {α : Type} (f : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun x => if x = r then v else f x

/-- Register write; writes to x0 are discarded. -/
def setReg (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else { s with regs := upd s.regs r v }

def setPc (s : State) (p : Word) : State := { s with pc := p }
def setMem (s : State) (m : Word → Byte) : State := { s with mem := m }
/-- (unit U19a) CSR write. -/
def setCsr (s : State) (c : BitVec 12) (v : Word) : State :=
  { s with csr := fun x => if x = c then v else s.csr x }

end State

/-! ## Memory, little-endian -/

/-- `n` bytes from `a` as a natural number, least significant byte first. -/
def readLE (m : Word → Byte) (a : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => (m a).toNat + 256 * readLE m (a + 1) n

/-- Store the low `n` bytes of `v` at `a`. -/
def writeLE (m : Word → Byte) (a : Word) (v : Nat) : Nat → (Word → Byte)
  | 0 => m
  | n + 1 =>
    let m' := writeLE m (a + 1) (v / 256) n
    fun x => if x = a then BitVec.ofNat 8 v else m' x

def read16 (m : Word → Byte) (a : Word) : Half := BitVec.ofNat 16 (readLE m a 2)

/-! ## Arithmetic -/

def mulhSS (x y : Word) : Word := ((x.signExtend 64 * y.signExtend 64) >>> 32).setWidth 32
def mulhSU (x y : Word) : Word := ((x.signExtend 64 * y.setWidth 64) >>> 32).setWidth 32
def mulhUU (x y : Word) : Word := ((x.setWidth 64 * y.setWidth 64) >>> 32).setWidth 32

/-- RISC-V division: by zero gives all ones; `MIN / -1` gives `MIN`. -/
def rvDiv (x y : Word) : Word := if y = 0 then BitVec.allOnes 32 else x.sdiv y
def rvDivu (x y : Word) : Word := if y = 0 then BitVec.allOnes 32 else x / y
/-- RISC-V remainder: by zero gives the dividend; `MIN % -1` gives 0. -/
def rvRem (x y : Word) : Word := if y = 0 then x else x.srem y
def rvRemu (x y : Word) : Word := if y = 0 then x else x % y

def bool32 (b : Bool) : Word := if b then 1 else 0

def evalR : ROp → Word → Word → Word
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .sll, x, y => x <<< (y.toNat % 32)
  | .slt, x, y => bool32 (x.slt y)
  | .sltu, x, y => bool32 (x.ult y)
  | .xor, x, y => x ^^^ y
  | .srl, x, y => x >>> (y.toNat % 32)
  | .sra, x, y => x.sshiftRight (y.toNat % 32)
  | .or, x, y => x ||| y
  | .and, x, y => x &&& y
  | .mul, x, y => x * y
  | .mulh, x, y => mulhSS x y
  | .mulhsu, x, y => mulhSU x y
  | .mulhu, x, y => mulhUU x y
  | .div, x, y => rvDiv x y
  | .divu, x, y => rvDivu x y
  | .rem, x, y => rvRem x y
  | .remu, x, y => rvRemu x y

def evalI : IOp → Word → Word → Word
  | .addi, x, i => x + i
  | .slti, x, i => bool32 (x.slt i)
  | .sltiu, x, i => bool32 (x.ult i)
  | .xori, x, i => x ^^^ i
  | .ori, x, i => x ||| i
  | .andi, x, i => x &&& i

def evalSh : ShOp → Word → Nat → Word
  | .slli, x, n => x <<< n
  | .srli, x, n => x >>> n
  | .srai, x, n => x.sshiftRight n

def evalBr : BrOp → Word → Word → Bool
  | .beq, x, y => x == y
  | .bne, x, y => x != y
  | .blt, x, y => x.slt y
  | .bge, x, y => !(x.slt y)
  | .bltu, x, y => x.ult y
  | .bgeu, x, y => !(x.ult y)

def LdOp.width : LdOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw => 4

def StOp.width : StOp → Nat
  | .sb => 1 | .sh => 2 | .sw => 4

/-- The loaded value, extended to 32 bits as the opcode says. -/
def loadVal (op : LdOp) (m : Word → Byte) (a : Word) : Word :=
  match op with
  | .lb => (BitVec.ofNat 8 (readLE m a 1)).signExtend 32
  | .lh => (BitVec.ofNat 16 (readLE m a 2)).signExtend 32
  | .lw => BitVec.ofNat 32 (readLE m a 4)
  | .lbu => BitVec.ofNat 32 (readLE m a 1)
  | .lhu => BitVec.ofNat 32 (readLE m a 2)

def aligned (a : Word) (n : Nat) : Prop := a.toNat % n = 0

instance (a : Word) (n : Nat) : Decidable (aligned a n) := inferInstanceAs (Decidable (_ = _))

/-- The effective address of a load or store. -/
def ea (s : State) (rs1 : Reg) (off : BitVec 12) : Word := s.reg rs1 + off.signExtend 32

/-- Continue at `t`, which must be 2-byte aligned. -/
def jumpTo (s : State) (t : Word) : Option State :=
  if aligned t 2 then some (s.setPc t) else none

/-- One instruction of `len` bytes (2 or 4, as `decodeAt` says). The length is the
    distance to the next instruction, and so the link value of a jump. -/
def exec (i : Instr) (len : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 32 len
  match i with
  | .lui rd imm => some ((s.setReg rd (imm.setWidth 32 <<< 12)).setPc next)
  | .auipc rd imm => some ((s.setReg rd (s.pc + imm.setWidth 32 <<< 12)).setPc next)
  | .jal rd off => jumpTo (s.setReg rd next) (s.pc + off.signExtend 32)
  | .jalr rd rs1 off =>
    -- The target is computed from rs1 before rd is written (rd may equal rs1).
    let t := (s.reg rs1 + off.signExtend 32) &&& ~~~1
    jumpTo (s.setReg rd next) t
  | .branch op rs1 rs2 off =>
    if evalBr op (s.reg rs1) (s.reg rs2) then jumpTo s (s.pc + off.signExtend 32)
    else some (s.setPc next)
  | .load op rd rs1 off =>
    let a := ea s rs1 off
    if aligned a op.width then some ((s.setReg rd (loadVal op s.mem a)).setPc next)
    else none
  | .store op rs1 rs2 off =>
    let a := ea s rs1 off
    if aligned a op.width then
      some ((s.setMem (writeLE s.mem a (s.reg rs2).toNat op.width)).setPc next)
    else none
  | .iop op rd rs1 imm => some ((s.setReg rd (evalI op (s.reg rs1) (imm.signExtend 32))).setPc next)
  | .shift op rd rs1 sh => some ((s.setReg rd (evalSh op (s.reg rs1) sh.toNat)).setPc next)
  | .rop op rd rs1 rs2 => some ((s.setReg rd (evalR op (s.reg rs1) (s.reg rs2))).setPc next)
  | .csr op rd src c =>
    -- The source is read before rd is written (rd may equal rs1); rd gets the old value.
    let old := s.csr c
    let v := match src with | .reg r => s.reg r | .imm u => u.setWidth 32
    let new := match op with | .rw => v | .rs => old ||| v | .rc => old &&& ~~~v
    let s' := if op.writes src then s.setCsr c new else s
    some ((s'.setReg rd old).setPc next)

end NoCompiler.RV32
