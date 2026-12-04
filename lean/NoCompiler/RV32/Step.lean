import NoCompiler.RV32.Machine

/-
Two step relations, as NoCompiler/Step.lean has for RV64.

`HwStep` is the machine: fetch the instruction at pc from memory (one parcel, or
two for a 32-bit instruction), execute it.

`Step c P` is what a proof steps through. It differs from `HwStep` in two ways,
both of which make it smaller:

* the instruction comes from the code image `c`, not from memory;
* every load and store has to lie in the permission `P`.

The program logic over `Step` (`Reach`, `Exec`) is NoCompiler/Core/Reach.lean.

Part of the trusted base.
-/
namespace NoCompiler.RV32

/-! ## Regions and permissions -/

/-- `size` bytes from `base`, wrapping at 2^32. -/
structure Region where
  base : Word
  size : Nat

namespace Region
def mem (r : Region) (x : Word) : Prop := (x - r.base).toNat < r.size
/-- The `n` bytes from `a` all lie in `r`. -/
def covers (r : Region) (a : Word) (n : Nat) : Prop := (a - r.base).toNat + n ≤ r.size
end Region

namespace Reg
abbrev zero : Reg := 0
abbrev ra : Reg := 1
abbrev sp : Reg := 2
abbrev gp : Reg := 3
abbrev tp : Reg := 4
end Reg

/-- What a run may touch.

The stack region `stk` is its own field, apart from `wr`. A byte of it may be read or written only
while it is not below the stack pointer: an interrupt handler saves registers below the sp of the
task it interrupts, so a byte below sp can change at any moment (docs/isa/trust.md). The other
regions are not tied to sp. -/
structure Perm where
  /-- Readable only. -/
  rd : List Region
  /-- Readable and writable. -/
  wr : List Region
  /-- The function's stack region: readable and writable at and above the current sp. -/
  stk : Region

namespace Perm
/-- The byte at `x` is in the stack region and not below `sp`. -/
def stackAt (P : Perm) (sp x : Word) : Prop := P.stk.mem x ∧ sp.toNat ≤ x.toNat

/-- The byte at `x` may be read when the stack pointer is `sp`. -/
def readableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.rd ++ P.wr, r.mem x) ∨ P.stackAt sp x
/-- The byte at `x` may be written when the stack pointer is `sp`. -/
def writableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stackAt sp x

/-- The byte at `x` may be written when the stack pointer is some value: the bytes `P` could ever
    let a run write. `Protected` and the memory frame read this, so they do not depend on a state. -/
def writable (P : Perm) (x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x

/-- Every byte of the `n` bytes from `a` may be read when the stack pointer is `sp`; the bytes need
    not lie in one region. -/
def canRead (P : Perm) (sp a : Word) (n : Nat) : Prop :=
  ∀ i, i < n → P.readableAt sp (a + BitVec.ofNat 32 i)
/-- Every byte of the `n` bytes from `a` may be written when the stack pointer is `sp`. -/
def canWrite (P : Perm) (sp a : Word) (n : Nat) : Prop :=
  ∀ i, i < n → P.writableAt sp (a + BitVec.ofNat 32 i)

theorem writable_of_at {P : Perm} {sp x : Word} (h : P.writableAt sp x) : P.writable x :=
  h.elim Or.inl fun h => Or.inr h.1
end Perm

/-- What an instruction at state `s` needs from the permission: the accesses lie in it for the sp of
    `s`, the state before the instruction. -/
def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (s.reg Reg.sp) (ea s rs1 off) op.width
  | .store op rs1 _ off, s => P.canWrite (s.reg Reg.sp) (ea s rs1 off) op.width
  | _, _ => True

/-! ## The code image -/

/-- Code as consecutive 16-bit parcels from `base`. -/
structure Code where
  base : Word
  halves : Array Half

namespace Code
/-- The instruction that starts at `pc`: `none` outside the image, at an odd offset,
    where the parcels do not decode, or where a 32-bit instruction would run past the end. -/
def fetch (c : Code) (pc : Word) : Option Decoded :=
  let off := (pc - c.base).toNat
  if off % 2 = 0 then
    c.halves[off / 2]?.bind fun lo => decodeAt lo c.halves[off / 2 + 1]?
  else none

/-- `x` is one of the code bytes. -/
def mem (c : Code) (x : Word) : Prop := (x - c.base).toNat < 2 * c.halves.size

/-- Memory holds the image: what the loader establishes before the first
    instruction runs. -/
def Loaded (c : Code) (m : Word → Byte) : Prop :=
  ∀ i (h : i < c.halves.size), read16 m (c.base + BitVec.ofNat 32 (2 * i)) = c.halves[i]
end Code

/-! ## Step relations -/

/-- The instruction the machine fetches at `pc`. The second parcel only matters for a
    32-bit instruction. -/
def fetchMem (m : Word → Byte) (pc : Word) : Option Decoded :=
  decodeAt (read16 m pc) (some (read16 m (pc + 2)))

/-- The machine. -/
inductive HwStep : State → State → Prop
  | exec {s s' : State} {d : Decoded} :
      aligned s.pc 2 → fetchMem s.mem s.pc = some d → exec d.instr d.len s = some s' → HwStep s s'

/-- What proofs step through: instructions from the image, accesses within `P`. -/
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s' → Step c P s s'

/-! ## The image and memory agree -/

/-- A second parcel that is only there in memory does not change what was decoded. -/
theorem decodeAt_some {lo : Half} {hi : Option Half} {d : Decoded} (x : Half)
    (h : decodeAt lo hi = some d) (hx : ∀ y, hi = some y → y = x) : decodeAt lo (some x) = some d := by
  unfold decodeAt at h ⊢
  split
  · rwa [ite_eq_left ‹_›] at h
  · rw [ite_eq_right ‹_›] at h
    split
    · rwa [ite_eq_left ‹_›] at h
    · rw [ite_eq_right ‹_›] at h
      cases hi with
      | none => cases h
      | some y => rw [hx y rfl] at h; exact h

/-- With the image loaded, the machine fetches what the image says. -/
theorem Code.fetchMem_eq {c : Code} {m : Word → Byte} (hl : c.Loaded m) {pc : Word} {d : Decoded}
    (h : c.fetch pc = some d) : fetchMem m pc = some d := by
  unfold Code.fetch at h
  dsimp only at h
  split at h
  · rename_i heven
    cases hlo : c.halves[(pc - c.base).toNat / 2]? with
    | none => rw [hlo] at h; cases h
    | some lo =>
      rw [hlo] at h
      obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.1 hlo
      have hpc : c.base + BitVec.ofNat 32 (2 * ((pc - c.base).toNat / 2)) = pc := by
        have e : 2 * ((pc - c.base).toNat / 2) = (pc - c.base).toNat := by omega
        rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      have h0 : read16 m pc = lo := by rw [← hget, ← hl _ hlt, hpc]
      unfold fetchMem
      rw [h0]
      refine decodeAt_some _ h (fun y hy => ?_)
      obtain ⟨hlt1, hget1⟩ := Array.getElem?_eq_some_iff.1 hy
      have hpc1 : c.base + BitVec.ofNat 32 (2 * ((pc - c.base).toNat / 2 + 1)) = pc + 2 := by
        rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, hpc]
        rfl
      rw [← hget1, ← hl _ hlt1, hpc1]
  · cases h

end NoCompiler.RV32
