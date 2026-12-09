import NoCompiler.RV32.Step
import NoCompiler.Core.Reach

/-
Function specifications for RV32 under the ILP32 ABI (the counterpart of
NoCompiler/Spec.lean and NoCompiler/A64/Spec.lean), for the ESP32-C61.

Part of the trusted base of an RV32 result: what a verified function guarantees is exactly
what this file says. Source: NoCompiler/Spec.lean (RV64), A64/Spec.lean, and the design
decisions of docs/rv32/phase4-design.md (approved 2026-12-03). This file imports no RV64
file: `Word` is `BitVec 32`.

`VerifiedImg c D entry spec`: called at `entry` with a return address (ra) outside its code
`D` and 2-byte aligned (C is on, so IALIGN is 16), a 16-byte aligned sp and the precondition,
every execution

* stays inside `D` until it returns to the entry ra, never gets stuck there (a step is
  taken only inside the permission, see `Step`), and terminates;
* touches only `reads`, `writes` and, of the `stack` bytes below the entry sp, those not below
  the current sp (`Perm.stackAt`: an access below the sp of the state it is made in is stuck);
  a stack byte that an instruction moves across the sp, in either direction, takes any value
  (`Perm.lost`, `Perm.gained`, `Step`), so what a later access reads back is a value the run stored
  while the byte was not below sp, or an arbitrary one; an instruction that leaves sp above the
  entry sp or below the bottom of the stack region (`Perm.spOk`) is stuck;
* (unit U14a) may also read words of the peripheral window (`ioWindow`, the same for every function)
  and write words of it outside the blocks of `ioDeny`, with `lw` and `sw` only; every byte of the
  window takes any value after every step (`Perm.Havoc`), so a read of a peripheral register is an
  arbitrary word;
* (unit U15a) every byte of `shared` (the global variables the function names) takes any value after
  every step (`Perm.Havoc`): other agents may write them at any moment, so a read of one is an arbitrary
  value and what the function stored there may be gone;
* returns with sp, gp, tp and s0 to s11 as they were (`Preserved`), and the postcondition.

Unlike RV64's, an RV32 state has no exit status (there is no ECALL), so a run either returns
or never leaves `D`; the latter is excluded by `Reach` (termination), and `Spec` has no
`onExit`.

(Unit U20a) `VerifiedImgStop c D entry spec stops` is `VerifiedImg` with a second way out: every
execution returns as above, or reaches the entry of one of `stops` (`Spec.DoneOrStop`), functions
that never return to their caller (`abort`, `__assert_func`; ABORT-1 in docs/isa/trust.md). Nothing
is said of the state at a stop, nor of what runs from there. `VerifiedImg`, `Spec.Done` and every
result stated with them are unchanged; with no stops the two say the same (`VerifiedImgStop.nil_iff`,
RV32/Stop.lean).

(Unit U23a) `VerifiedImgP c D entry spec stops` is `VerifiedImgStop` without termination: from every
entry state with the precondition, every prefix of every execution is safe as above (inside `D`, never
stuck there, inside the permission, within the sp bounds), and where an execution leaves `D` it has
returned as `Done` says or reached one of `stops`. Unlike `Exec` it does not exclude a run that never
leaves `D` (the case `Reach` excludes above): `Core.ExecP` quantifies over prefixes of every length,
and a run may stay in `D` for ever. A function that never leaves `D` from any entry meets it whatever its postcondition.
`VerifiedImg`, `VerifiedImgStop` and every result stated with them are unchanged; each gives
`VerifiedImgP` (`VerifiedImg.toP`, `VerifiedImgStop.toP`, RV32/Partial.lean).

Not stated here: the frame of the memory (the bytes the permission does not let the run write
are unchanged), and the machine-level theorems (`HwStep`, `Code.Loaded`, `Protected`); those
come with the adequacy file.

The environment assumed (one thread of control, interrupts that write only below the current
sp, no DMA into the memory the function holds, and what a peripheral access may do, IO-1 to IO-3)
is in docs/isa/trust.md. What the model says of sp
is `Perm.stackAt` (the accesses), `Perm.lost` and `Perm.gained` (the bytes that go below sp, and
those that come back from below) and `Perm.spOk` (sp within the stack region's bounds); a stack byte that was
below sp between a store and a load of it reads back as an arbitrary value (trust.md).
-/
namespace NoCompiler.RV32

/-! ## Code region -/

/-- A code region, as a list of (start, length in bytes) ranges. Decidable, so `D.mem pc`
    for a concrete pc is settled by `decide`. -/
abbrev Dom := List (Word × Nat)

def Dom.mem (D : Dom) (x : Word) : Prop := D.any (fun r => decide ((x - r.1).toNat < r.2)) = true

instance (D : Dom) (x : Word) : Decidable (D.mem x) := inferInstanceAs (Decidable (_ = _))

def Dom.sub (D E : Dom) : Prop := ∀ x, D.mem x → E.mem x

/-! ## Reach and Exec

The program logic is NoCompiler/Core/Reach.lean over `Step`; a state is live while its pc is
in `D` (there is no exit status). -/

def InD (D : Dom) (s : State) : Prop := D.mem s.pc

/-- Every run from `s` reaches a state satisfying `Q`, stepping only inside `D`, never stuck
    there, and terminating. -/
abbrev Reach (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.Reach (Step c P) (InD D) Q

/-- Run inside `D` until the first state outside it; `Q` holds there. -/
abbrev Exec (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.Exec (Step c P) (InD D) Q

/-- (unit U23a) `Exec` without termination: every prefix of every run from `s` stays inside `D`
    and is never stuck there, and where a run leaves `D`, `Q` holds. A run may stay in `D` for
    ever. -/
abbrev ExecP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.ExecP (Step c P) (InD D) Q

/-! ## Specifications -/

/-- The registers a callee gives back unchanged: sp, gp, tp, s0 to s11. -/
def preservedRegs : List Reg := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Preserved (s s' : State) : Prop := ∀ r ∈ preservedRegs, s'.reg r = s.reg r

structure Spec (α : Type) where
  pre : α → State → Prop
  /-- On return: the entry state, the state at the return address. -/
  post : α → State → State → Prop
  reads : α → State → List Region := fun _ _ => []
  writes : α → State → List Region := fun _ _ => []
  /-- Bytes of stack below the entry sp the function may use. -/
  stack : Nat := 0
  /-- (unit U15a) Regions other agents may write at any moment (`Perm.sh`). -/
  shared : α → State → List Region := fun _ _ => []

namespace Spec
variable {α : Type}

def stackRegion (s : State) (n : Nat) : Region := ⟨s.reg Reg.sp - BitVec.ofNat 32 n, n⟩

def perm (sp : Spec α) (a : α) (s : State) : Perm :=
  { rd := sp.reads a s, wr := sp.writes a s, stk := stackRegion s sp.stack, sh := sp.shared a s }

/-- The top of the stack region of a permission whose region is `stackRegion s n` is the entry sp,
    whatever `n` is. -/
theorem top_of_stk {P : Perm} {s : State} {n : Nat} (hP : P.stk = stackRegion s n) :
    P.top = s.reg Reg.sp := by
  unfold Perm.top
  rw [hP]
  simp only [stackRegion]
  bv_omega

/-- An sp between the bottom of the stack region (`stack ≤ sp0` so it does not wrap) and the entry sp
    is within the bounds `Step` requires. -/
theorem spOk_of_bounds {P : Perm} {s : State} {n : Nat} (hP : P.stk = stackRegion s n)
    (hn : n ≤ (s.reg Reg.sp).toNat) {v : Word} (h1 : v.toNat ≤ (s.reg Reg.sp).toNat)
    (h2 : (s.reg Reg.sp).toNat - n ≤ v.toNat) : P.spOk v := by
  unfold Perm.spOk
  rw [top_of_stk hP]
  refine ⟨?_, h1⟩
  rw [hP]
  show (s.reg Reg.sp - BitVec.ofNat 32 n).toNat ≤ v.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (s.reg Reg.sp).isLt
  omega

/-- How a run of the function ends, seen from its entry state `s`: at the entry return
    address, with the callee-saved registers and the postcondition. -/
def Done (sp : Spec α) (a : α) (s s' : State) : Prop :=
  s'.pc = s.reg Reg.ra ∧ Preserved s s' ∧ sp.post a s s'

/-- (unit U20a) How a run of the function ends when it may also stop: as `Done`, or at the entry
    of one of `stops`, functions that never return to their caller (ABORT-1 in docs/isa/trust.md).
    Nothing is said of the state at a stop. -/
def DoneOrStop (sp : Spec α) (stops : List Word) (a : α) (s s' : State) : Prop :=
  sp.Done a s s' ∨ s'.pc ∈ stops

end Spec

/-- The conditions under which a function may be entered. -/
structure Entry (D : Dom) (entry : Word) (s : State) : Prop where
  pc : s.pc = entry
  ret : ¬ D.mem (s.reg Reg.ra)
  /-- With C on, a return address is a multiple of 2 (IALIGN is 16). -/
  retAligned : aligned (s.reg Reg.ra) 2
  sp : aligned (s.reg Reg.sp) 16

/-- The function at `entry`, with code region `D` in image `c`, meets `sp`: from every
    entry state satisfying the precondition, every run stays safe, terminates, and ends as
    `Done` says. -/
def VerifiedImg {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.Done a s) s

/-- (unit U20a) The function at `entry`, with code region `D` in image `c`, meets `sp` or stops:
    from every entry state satisfying the precondition, every run stays safe, terminates, and
    ends as `Done` says or at the entry of one of `stops`. -/
def VerifiedImgStop {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α)
    (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.DoneOrStop stops a s) s

/-- (unit U23a) `VerifiedImgStop` without termination: from every entry state satisfying the
    precondition, every prefix of every run stays safe, and where a run leaves `D` it ends as
    `Done` says or at the entry of one of `stops`. A run may go on for ever. -/
def VerifiedImgP {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α)
    (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → ExecP c (sp.perm a s) D (sp.DoneOrStop stops a s) s

end NoCompiler.RV32
