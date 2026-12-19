import NoCompiler.RV32.Sound.Main
import NoCompiler.RV32.Frame
import TypedTests.RV32Check
import TypedTests.RV32Spec

/-
The RV32 checker (NoCompiler/RV32/Check.lean) on stack frames (phase5-widening-design.md, unit U8),
with hand-written parcel sequences and records:

* `frame`: the prologue and the epilogue of a function that keeps a value in s0 and calls nothing.
  `c.addi sp, -16`, `c.swsp ra, 12(sp)`, `c.swsp s0, 8(sp)`, the body clobbers s0, then
  `c.lwsp s0, 8(sp)`, `c.lwsp ra, 12(sp)`, `c.addi sp, 16`, `ret`. The stores make two slots (at `sp₀ - 4`
  and `sp₀ - 8`); the loads give the registers the slots' types, which `retOk` reads.
* `loop`: a loop whose body only reads the saved slot (`lw a4, 8(sp)`); the slot is part of the type at
  the head of the loop, and the epilogue after it restores s0.

The signature of `frame` (the annotation language, written out; `loop` adds `where 0 <= q < 2^32`):

    fn frame [p, q]
      in     a0: int(p), a1: int(q)
      stack  16

The refused programs, each by one reason (`check = false`, and the `instr` of the point that refuses it,
`true` for the ones before):

* a store below the current sp, with the stack region large enough (`below`);
* a load of the saved slot after sp was raised past it (`afterRestore`);
* the same load after sp was lowered again: the access is in the stack region and not below sp, and only
  the slot filter of the sp rule refuses it, since s0 is then an unknown word and `retOk` fails
  (`relower`). The filter is not a gap in the trusted base: `Step` lets the slot take any value when sp
  is raised past it (U8-5), so the code does not meet the signature (`Relower.relower_not_meets`);
* the saved slot overwritten by one byte (`byteOver`);
* (the theorem, not the checker, excludes two more since U8-6: sp above the entry sp,
  `Raise.raise_not_meets`, and a read of what a lowering of sp reaches, `Lower.lower_not_meets`)
* s0 not restored (`noRestore`);
* the frame larger than `stack` (`frame` with `stack 8`);
* a misaligned word store (`misaligned`).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Frame
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Loop)

def a4 : Reg := 14

/-- Parameters `p = 0`, `q = 1`; the kept registers' variables 2 to 17 (`keptVars`): ra is 2, sp 3, s0 6;
    the loop's `i` is 21; the checker's fresh variables start at 30. -/
def p : IExpr := .var 0
def q : IExpr := .var 1
def i : IExpr := .var 21
def raV : IExpr := .var 2
def spV : IExpr := .var 3
def s0V : IExpr := .var 6

/-- `sp₀ - 16`, as the checker writes `sp + (-16)`: the variable of the entry sp, with `const = -16`. -/
def m16 : IExpr := ⟨-16, [(1, 3)]⟩

def sigOf (stack : Nat) : Sig :=
  { params := [0, 1], inRegs := [(a0, p), (a1, q)], stack := stack }

/-- The type at the entry. -/
def T0 : Ty := ⟨[(a0, p), (a1, q)] ++ keptTy, [], .search, [], false, none⟩

def entry : Word := 0x42000000

/-- The type after `addi sp, sp, -16`. -/
def F1 : Ty := T0.setReg Reg.sp m16

/-! ## frame -/

def frameCode : Code :=
  Code.single 0x42000000 #[
    0x1141, 0xc606, 0xc422, 0x842a, 0x0405, 0x8522, 0x4422, 0x40b2, 0x0141, 0x8082]

example : frameCode.fetch 0x42000000 = some ⟨.iop .addi Reg.sp Reg.sp (-16), 2⟩ := by decide
example : frameCode.fetch 0x42000002 = some ⟨.store .sw Reg.sp Reg.ra 12, 2⟩ := by decide
example : frameCode.fetch 0x42000004 = some ⟨.store .sw Reg.sp 8 8, 2⟩ := by decide
example : frameCode.fetch 0x4200000c = some ⟨.load .lw 8 Reg.sp 8, 2⟩ := by decide
example : frameCode.fetch 0x4200000e = some ⟨.load .lw Reg.ra Reg.sp 12, 2⟩ := by decide
example : frameCode.fetch 0x42000010 = some ⟨.iop .addi Reg.sp Reg.sp 16, 2⟩ := by decide

/-- The record: after `c.swsp ra, 12(sp)` the word at `sp₀ - 4` is ra's entry value; after
    `c.swsp s0, 8(sp)` the one at `sp₀ - 8` is s0's. The loads give ra and s0 their entry types again. -/
def frameTypes : List (Nat × Ty) :=
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := { F2 with slots := [(-8, s0V), (-4, raV)] }
  let F4 := F3.setReg 8 p
  let F5 := F4.setReg 8 ⟨1, [(1, 0)]⟩
  let F6 := F5.setReg a0 ⟨1, [(1, 0)]⟩
  let F7 := F6.setReg 8 s0V
  let F8 := F7.setReg Reg.ra raV
  let F9 := { F8.setReg Reg.sp spV with slots := [] }
  [(0, T0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5), (6, F6), (7, F7), (8, F8), (9, F9)]

def frame : Fn :=
  { sig := sigOf 16, entry := entry, size := 10, regVar := keptVars, types := frameTypes, fresh := 30 }

theorem frame_check : frame.check frameCode = true := by decide +kernel

/-- `frame` meets its signature: with a 16-byte stack it stays inside its 20 bytes and the 16 bytes
    below the entry sp, never below the sp of the moment, never gets stuck, terminates, and returns to
    `ra` with sp, gp, tp and s0 to s11 as on entry. -/
theorem frame_meets (T : TokEnv) : Meets frameCode [(0x42000000, 20)] 0x42000000 T (sigOf 16) :=
  frame.check_sound frameCode T frame_check rfl

/-- info: 'TypedTests.RV32Frame.frame_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_meets

example : (List.range 10).all (frame.instr frameCode) = true := by decide +kernel

/-- The memory frame (`VerifiedImg.frame`): the function writes only inside its stack region, and
    every other byte is as it was. -/
theorem frame_frame (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) (s : State)
    (he : Entry [(0x42000000, 20)] 0x42000000 s) (hpre : (Sig.spec (sigOf 16) T).pre a s) :
    Exec frameCode ((Sig.spec (sigOf 16) T).perm a s) [(0x42000000, 20)]
      (fun s' => (Sig.spec (sigOf 16) T).Done a s s' ∧
        ∀ x, ¬ ((Sig.spec (sigOf 16) T).perm a s).writable x → s'.mem x = s.mem x) s :=
  VerifiedImg.frame (frame_meets T) a s he hpre

/-- info: 'TypedTests.RV32Frame.frame_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_frame

/-- `pre_sat`: an entry state exists (sp 16-aligned and above the stack size, ra outside the code). -/
def frameWit : Wit := { vals := [(0, 0), (1, 0)], sp := 0x40820000, ra := 0x4200c000 }
example : frame.satOk frameCode frameWit = true := by decide +kernel

/-! ## A loop that reads the saved slot -/

def loopCode : Code :=
  Code.single 0x42000000 #[
    0x1141, 0xc422, 0x4781, 0x9563, 0x00b7, 0x4422, 0x0141, 0x8082, 0x4722, 0x0785, 0xbfcd]

example : loopCode.fetch 0x42000006 = some ⟨.branch .bne 15 a1 10, 4⟩ := by decide
example : loopCode.fetch 0x42000010 = some ⟨.load .lw a4 Reg.sp 8, 2⟩ := by decide
example : loopCode.fetch 0x42000014 = some ⟨.jal 0 (-14), 2⟩ := by decide

/-- The loop head: `a5 = i`, `0 ≤ i ≤ q`, sp lowered, the slot at `sp₀ - 8` is s0's entry value. -/
def hd : Ty :=
  { (F1.setReg 15 i) with facts := [.le (.lit 0) i, .le i q], slots := [(-8, s0V)] }

def loopTypes : List (Nat × Ty) :=
  let L2 := { F1 with slots := [(-8, s0V)] }
  let L5 : Ty := { hd with facts := [] }
  let L6 := L5.setReg 8 s0V
  let L7 := { L6.setReg Reg.sp spV with slots := [] }
  let L8 : Ty := { hd with facts := hd.facts ++ [.lt i q] }
  let L9 := L8.setReg a4 s0V
  let L10 := L9.setReg 15 ⟨1, [(1, 21)]⟩
  [(0, T0), (1, F1), (2, L2), (3, hd), (5, L5), (6, L6), (7, L7), (8, L8), (9, L9), (10, L10)]

/-- `q` is a word: the loop counts `i` up to it (`bne a5, a1`). -/
def loopSig : Sig := { sigOf 16 with pre := .and (.le (.lit 0) q) (.lt q (.lit (2 ^ 32))) }

def loopFn : Fn :=
  { sig := loopSig, entry := entry, size := 11, regVar := keptVars, types := loopTypes, fresh := 30,
    loops := [{ head := 3, last := 10, vars := [21], meas := q.sub i }] }

theorem loop_check : loopFn.check loopCode = true := by decide +kernel

theorem loop_meets (T : TokEnv) : Meets loopCode [(0x42000000, 22)] 0x42000000 T loopSig :=
  loopFn.check_sound loopCode T loop_check rfl

/-- info: 'TypedTests.RV32Frame.loop_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_meets

/-- Without the slot in the types of the loop, the load in the body (`lw a4, 8(sp)`) is a load in the
    stack and gives an unknown word, and so does the load that restores s0: the records, which say that
    a4 and s0 are the saved value, are refused there. -/
def loopNoSlotFn : Fn :=
  { loopFn with types := loopTypes.map fun (k, S) => (k, { S with slots := [] }) }
theorem loop_no_slot : loopNoSlotFn.check loopCode = false := by decide +kernel
example : loopNoSlotFn.instr loopCode 5 = false := by decide +kernel
example : loopNoSlotFn.instr loopCode 8 = false := by decide +kernel
example : (List.range 5).all (loopNoSlotFn.instr loopCode) = true := by decide +kernel

/-! ## Negative variants -/

/-- A store below the current sp (`sw s0, -4(sp)` after `addi sp, sp, -16`), with a stack of 32 bytes so
    that the access is inside the stack region and only the sp refuses it. -/
def belowCode : Code :=
  Code.single 0x42000000 #[0x1141, 0x2e23, 0xfe81, 0x0141, 0x8082]
def belowFn : Fn :=
  { sig := sigOf 32, entry := entry, size := 5, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, F1), (3, F1), (4, T0)] }
theorem below_refused : belowFn.check belowCode = false := by decide +kernel
example : belowFn.instr belowCode 0 = true := by decide +kernel
example : belowFn.instr belowCode 1 = false := by decide +kernel
/-- A load of a saved slot after sp was raised: `lw s0, -8(sp)` at `sp = sp₀`. -/
def afterRestoreCode : Code :=
  Code.single 0x42000000 #[0x1141, 0xc422, 0x0141, 0x2403, 0xff81, 0x8082]
def afterRestoreFn : Fn :=
  { sig := sigOf 16, entry := entry, size := 6, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, F1), (2, { F1 with slots := [(-8, s0V)] }), (3, T0), (5, T0)] }
theorem after_restore_refused : afterRestoreFn.check afterRestoreCode = false := by decide +kernel
example : (List.range 3).all (afterRestoreFn.instr afterRestoreCode) = true := by decide +kernel
example : afterRestoreFn.instr afterRestoreCode 3 = false := by decide +kernel

/-- sp raised, then lowered again, then the slot read: the access is in the stack region and at or above
    the sp, the stack check passes, and the slot is gone (raising sp dropped it), so s0 is an unknown
    word and `retOk` refuses the return. -/
def relowerCode : Code :=
  Code.single 0x42000000 #[0x1141, 0xc422, 0x0141, 0x1141, 0x4422, 0x0141, 0x8082]
def relowerFn : Fn :=
  { sig := sigOf 16, entry := entry, size := 7, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, F1), (2, { F1 with slots := [(-8, s0V)] }), (3, T0), (4, F1),
      (5, F1.setAny 8 30), (6, T0.setAny 8 30)] }
theorem relower_refused : relowerFn.check relowerCode = false := by decide +kernel
example : (List.range 6).all (relowerFn.instr relowerCode) = true := by decide +kernel
example : relowerFn.instr relowerCode 6 = false := by decide +kernel
/-- The record that says s0 is back, at the point after the load: the load is refused. -/
def relowerLieFn : Fn :=
  { relowerFn with types := [(0, T0), (1, F1), (2, { F1 with slots := [(-8, s0V)] }), (3, T0), (4, F1),
      (5, F1), (6, T0)] }
theorem relower_lie_refused : relowerLieFn.check relowerCode = false := by decide +kernel
example : relowerLieFn.instr relowerCode 4 = false := by decide +kernel

/-! ## The theorem excludes the `relower` pattern

`relowerFn` is refused by the checker, and so is the lie that s0 is back. What the theorem says of the
code itself: `relowerCode` does not meet the signature of `frame` (s0 is given back as on entry),
because `Step` lets the slot take any value when sp is raised past it. The run below is a legal chain of
`Step`s; the only step that is not `exec`'s plain result is the raise of sp at the third instruction,
which sets one byte of the slot to 1 (the byte that an interrupt between the raise and the second
`addi sp, sp, -16` may have written). The load then reads 1 into s0, and s0 was 0 at the entry. -/
namespace Relower

instance (r : Region) (x : Word) : Decidable (r.mem x) :=
  inferInstanceAs (Decidable ((x - r.base).toNat < r.size))

def sp0 : Word := 0x40820000
def ra0 : Word := 0x4200c000

/-- The entry state: s0 (x8) is 0, and so is all of memory. -/
def start : State :=
  { regs := fun r => if r = 1 then ra0 else if r = 2 then sp0 else 0, pc := entry, mem := fun _ => 0 }

def D : Dom := [(0x42000000, 14)]

theorem start_entry : Entry D entry start := ⟨rfl, by decide, by decide, by decide⟩

theorem start_pre (T : TokEnv) :
    (NoCompiler.RV32.Sig.spec (sigOf 16) T).pre ((fun _ => 0), fun _ => []) start := by
  unfold NoCompiler.RV32.Sig.spec NoCompiler.RV32.Sig.Pre
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [sigOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (unfold HasInt; decide)
  · exact rfl
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc
  · intro i j hi; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hi
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc
  · refine ⟨by decide, fun c hc => ?_, stackRegion_io (by decide) (by decide)⟩
    simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc

/-- The state after `addi sp, sp, imm` (2 bytes). -/
def addiSp (s : State) (imm : BitVec 12) : State :=
  (s.setReg Reg.sp (s.reg Reg.sp + imm.signExtend 32)).setPc (s.pc + 2)

def s1 : State := addiSp start (-16)
/-- `c.swsp s0, 8(sp)`. -/
def s2 : State :=
  (s1.setMem (writeLE s1.mem (ea s1 Reg.sp 8) (s1.reg 8).toNat 4)).setPc (s1.pc + 2)
def s3 : State := addiSp s2 16
/-- What `Step` allows after the raise of sp: one byte of the slot, at `sp₀ - 8`, is 1. -/
def s3' : State := { s3 with mem := fun x => if x = sp0 - 8 then 1 else s3.mem x }
def s4 : State := addiSp s3' (-16)
/-- `c.lwsp s0, 8(sp)`. -/
def s5 : State := (s4.setReg 8 (loadVal .lw s4.mem (ea s4 Reg.sp 8))).setPc (s4.pc + 2)
def s6 : State := addiSp s5 16
def s7 : State := s6.setPc (s6.reg Reg.ra)

/-- Run a step of the code from a state. -/
theorem next_step {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s s' : State}
    (h : Exec c P D Q s) (hd : D.mem s.pc) (hs : Step c P s s') : Exec c P D Q s' := by
  unfold Exec NoCompiler.Core.Exec at h ⊢
  cases h with
  | done hq => exact absurd hd hq.1
  | step _ _ hall => exact hall _ hs

theorem step_addi {c : Code} {P : Perm} {s : State} {imm : BitVec 12}
    (hP : P.stk = Spec.stackRegion start 16)
    (hle : ((addiSp s imm).reg Reg.sp).toNat ≤ (start.reg Reg.sp).toNat)
    (hge : (start.reg Reg.sp).toNat - 16 ≤ ((addiSp s imm).reg Reg.sp).toNat)
    (hf : c.fetch s.pc = some ⟨.iop .addi Reg.sp Reg.sp imm, 2⟩) :
    Step c P s (addiSp s imm) :=
  .exec hf trivial rfl (Spec.spOk_of_bounds hP (by decide) hle hge) (Perm.Havoc.refl _ _ _)

theorem step_store {P : Perm} (hP : P.stk = Spec.stackRegion start 16)
    (hf : relowerCode.fetch s1.pc = some ⟨.store .sw Reg.sp 8 8, 2⟩) :
    Step relowerCode P s1 s2 :=
  .exec hf (Or.inl fun i hi => Or.inr (by
    show P.stk.mem _ ∧ _
    rw [hP]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [StOp.width] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide)) rfl
    (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide)) (Perm.Havoc.refl _ _ _)

theorem step_load {P : Perm} (hP : P.stk = Spec.stackRegion start 16)
    (hf : relowerCode.fetch s4.pc = some ⟨.load .lw 8 Reg.sp 8, 2⟩) :
    Step relowerCode P s4 s5 :=
  .exec hf (Or.inl fun i hi => Or.inr (by
    show P.stk.mem _ ∧ _
    rw [hP]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [LdOp.width] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide)) rfl
    (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide)) (Perm.Havoc.refl _ _ _)

/-- The raise of sp at the third instruction, with the byte at `sp₀ - 8` set to 1: it is in the stack
    region and was not below the old sp (`sp₀ - 16`), and is below the new one (`sp₀`), so `Step`
    lets it take any value. -/
theorem step_raise {P : Perm} (hP : P.stk = Spec.stackRegion start 16)
    (hf : relowerCode.fetch s2.pc = some ⟨.iop .addi Reg.sp Reg.sp 16, 2⟩) :
    Step relowerCode P s2 s3' :=
  .exec hf trivial rfl (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide))
    ⟨rfl, rfl, fun x hx _ _ _ => by
      show (if x = sp0 - 8 then 1 else s3.mem x) = s3.mem x
      by_cases hxe : x = sp0 - 8
      · exfalso
        subst hxe
        refine hx ⟨?_, ?_⟩
        · show P.stk.mem _ ∧ _
          rw [hP]
          decide
        · show ¬ (P.stk.mem _ ∧ _)
          rw [hP]
          decide
      · exact ite_eq_right_iff.2 (fun h => absurd h hxe)⟩

/-- **`relowerCode` does not meet the signature of `frame`.** It stores s0 at `sp₀ - 8`, raises sp past
    the slot, lowers it again and loads the slot into s0; a run in which the slot holds 1 in between ends
    with s0 = 1, but the signature gives s0 back as it was at the entry (0 here). -/
theorem relower_not_meets (T : TokEnv) :
    ¬ Meets relowerCode D entry T (sigOf 16) := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((NoCompiler.RV32.Sig.spec (sigOf 16) T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 16 := rfl
  have r1 := next_step hr (by decide) (step_addi (P := _) (imm := -16) hP (by decide) (by decide) (by decide))
  have r2 := next_step r1 (by decide) (step_store hP (by decide))
  have r3 := next_step r2 (by decide) (step_raise hP (by decide))
  have r4 := next_step r3 (by decide)
    (step_addi (P := _) (imm := -16) (s := s3') hP (by decide) (by decide) (by decide))
  have r5 := next_step r4 (by decide) (step_load hP (by decide))
  have r6 := next_step r5 (by decide)
    (step_addi (P := _) (imm := 16) (s := s5) hP (by decide) (by decide) (by decide))
  have r7 := next_step r6 (by decide) (.exec (d := ⟨.jalr 0 1 0, 2⟩) (by decide) trivial
    (TypedTests.RV32Spec.exec_ret s6 (by decide))
    (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide)) (Perm.Havoc.refl _ _ _))
  unfold Exec NoCompiler.Core.Exec at r7
  cases r7 with
  | done hq =>
    have hs0 := hq.2.2.1 8 (by decide)
    exact absurd hs0 (by decide)
  | step hd _ _ => exact absurd hd (by show ¬ D.mem _; decide)

/-- info: 'TypedTests.RV32Frame.Relower.relower_not_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relower_not_meets

end Relower

/-! ## The theorem excludes an sp above the entry sp, and a read of what lowering sp reaches (U8-6)

Two more things `Step` says since U8-6, each shown by code that does not meet the signature of `frame`
(`sigOf 16`):

* `Raise.raise_not_meets`: `c.addi sp, 16` takes sp to the entry sp plus 16, above the top of the stack
  region. That result is not a `Step`, so the run is stuck on the first instruction and `Meets` fails.
  (Returning with sp equal to the entry sp stays allowed, with `stack 0` too: `TypedTests.RV32Spec.meets`.)
* `Lower.lower_not_meets`: `c.addi sp, -16`, `c.lwsp s0, 8(sp)`, `c.addi sp, 16`, `ret`. The load reads
  a word of the stack region at or above the new sp that nothing stored: the lowering of sp brought it
  from below sp, where an interrupt may have written it, so `Step` lets it hold any value, and a run in
  which the word is 1 ends with s0 = 1, not as at the entry (0 here). -/
namespace Raise
open Relower

/-- `c.addi sp, 16`, `ret`. -/
def raiseCode : Code := Code.single 0x42000000 #[0x0141, 0x8082]

theorem raise_not_meets (T : TokEnv) : ¬ Meets raiseCode D entry T (sigOf 16) := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((NoCompiler.RV32.Sig.spec (sigOf 16) T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 16 := rfl
  unfold Exec NoCompiler.Core.Exec at hr
  cases hr with
  | done hq => exact absurd (show D.mem start.pc by decide) hq.1
  | step _ hex _ =>
    obtain ⟨s', hs⟩ := hex
    cases hs with
    | exec hf _ hx hsp _ =>
      have hf' : raiseCode.fetch start.pc = some ⟨.iop .addi Reg.sp Reg.sp 16, 2⟩ := by decide
      rw [hf'] at hf
      cases hf
      have hx' : exec (.iop .addi Reg.sp Reg.sp 16) 2 start = some (addiSp start 16) := rfl
      have e : addiSp start 16 = _ := Option.some.inj (hx'.symm.trans hx)
      rw [← e] at hsp
      unfold Perm.spOk at hsp
      rw [Spec.top_of_stk hP] at hsp
      exact absurd hsp.2 (by decide)

/-- info: 'TypedTests.RV32Frame.Raise.raise_not_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raise_not_meets

end Raise

namespace Lower
open Relower

/-- `c.addi sp, -16`, `c.lwsp s0, 8(sp)`, `c.addi sp, 16`, `ret`. -/
def lowerCode : Code := Code.single 0x42000000 #[0x1141, 0x4422, 0x0141, 0x8082]

def t1 : State := addiSp start (-16)
/-- What `Step` allows after the lowering: the byte at `sp₀ - 8`, which the lowering brings from below
    the stack pointer, is 1. -/
def t1' : State := { t1 with mem := fun x => if x = sp0 - 8 then 1 else t1.mem x }
/-- `c.lwsp s0, 8(sp)`: s0 is the word at `sp₀ - 8`. -/
def t2 : State := (t1'.setReg 8 (loadVal .lw t1'.mem (ea t1' Reg.sp 8))).setPc (t1'.pc + 2)
def t3 : State := addiSp t2 16
def t4 : State := t3.setPc (t3.reg Reg.ra)

theorem step_lower {P : Perm} (hP : P.stk = Spec.stackRegion start 16)
    (hf : lowerCode.fetch start.pc = some ⟨.iop .addi Reg.sp Reg.sp (-16), 2⟩) :
    Step lowerCode P start t1' :=
  .exec hf trivial rfl (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide))
    ⟨rfl, rfl, fun x _ hg _ _ => by
      show (if x = sp0 - 8 then 1 else t1.mem x) = t1.mem x
      by_cases hxe : x = sp0 - 8
      · exfalso
        subst hxe
        refine hg ⟨?_, ?_⟩
        · show ¬ (P.stk.mem _ ∧ _)
          rw [hP]
          decide
        · show P.stk.mem _ ∧ _
          rw [hP]
          decide
      · exact ite_eq_right_iff.2 (fun h => absurd h hxe)⟩

theorem step_load {P : Perm} (hP : P.stk = Spec.stackRegion start 16)
    (hf : lowerCode.fetch t1'.pc = some ⟨.load .lw 8 Reg.sp 8, 2⟩) :
    Step lowerCode P t1' t2 :=
  .exec hf (Or.inl fun i hi => Or.inr (by
    show P.stk.mem _ ∧ _
    rw [hP]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [LdOp.width] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide)) rfl
    (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide)) (Perm.Havoc.refl _ _ _)

/-- **`lowerCode` does not meet the signature of `frame`.** The word it reads at `sp₀ - 8` was never
    stored; lowering sp brought it from below the stack pointer, so a run in which it holds 1 ends with
    s0 = 1, but the signature gives s0 back as it was at the entry (0 here). -/
theorem lower_not_meets (T : TokEnv) : ¬ Meets lowerCode D entry T (sigOf 16) := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((NoCompiler.RV32.Sig.spec (sigOf 16) T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 16 := rfl
  have r1 := next_step hr (by decide) (step_lower hP (by decide))
  have r2 := next_step r1 (by decide) (step_load hP (by decide))
  have r3 := next_step r2 (by decide)
    (step_addi (P := _) (imm := 16) (s := t2) (c := lowerCode) hP (by decide) (by decide) (by decide))
  have r4 := next_step r3 (by decide) (.exec (d := ⟨.jalr 0 1 0, 2⟩) (by decide) trivial
    (TypedTests.RV32Spec.exec_ret t3 (by decide))
    (Spec.spOk_of_bounds hP (by decide) (by decide) (by decide)) (Perm.Havoc.refl _ _ _))
  unfold Exec NoCompiler.Core.Exec at r4
  cases r4 with
  | done hq =>
    have hs0 := hq.2.2.1 8 (by decide)
    exact absurd hs0 (by decide)
  | step hd _ _ => exact absurd hd (by show ¬ D.mem _; decide)

/-- info: 'TypedTests.RV32Frame.Lower.lower_not_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_not_meets

end Lower

/-! ## The theorem excludes an sp outside the stack region's bounds (U8-6, the wrap-around)

`Perm.spOk` bounds sp by `[base, top]` of the stack region, so an sp that wraps past 2^32 to a small
number, and an sp lowered below the bottom of the region, are not `Step`s either: the run is stuck on the
instruction and `Meets` fails. (With only the upper bound, `Raise.raise_wrap_not_meets` below would have
been a step: sp becomes 0, which is not above the top, and every stack byte would count as at or above
it.) `first_stuck` is the shape of the three demonstrations: the first instruction has no `Step`. -/
namespace Stuck
open Relower

/-- If the result of a code's first instruction has an sp that `spOk` refuses for every permission whose
    stack region is `stackRegion st n`, the code does not meet a signature with stack `n`. -/
theorem first_stuck {c : Code} (T : TokEnv) (n : Nat) {st : State} (he : Entry D entry st)
    (hpre : (NoCompiler.RV32.Sig.spec (sigOf n) T).pre ((fun _ => 0), fun _ => []) st)
    {i : Instr} {len : Nat} {s₁ : State} (hf : c.fetch st.pc = some ⟨i, len⟩)
    (hx : exec i len st = some s₁)
    (hbad : ∀ P : Perm, P.stk = Spec.stackRegion st n → ¬ P.spOk (s₁.reg Reg.sp)) :
    ¬ Meets c D entry T (sigOf n) := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) st he hpre
  unfold Exec NoCompiler.Core.Exec at hr
  cases hr with
  | done hq => exact absurd (show D.mem st.pc by rw [he.pc]; decide) hq.1
  | step _ hex _ =>
    obtain ⟨s', hs⟩ := hex
    cases hs with
    | exec hf' _ hx' hsp _ =>
      rw [hf] at hf'
      cases hf'
      have e := Option.some.inj (hx'.symm.trans hx)
      rw [e] at hsp
      exact hbad _ rfl hsp

/-- The entry state of the wrap-around: sp is 16 below the end of the address space. -/
def startW : State :=
  { regs := fun r => if r = 1 then ra0 else if r = 2 then 0xFFFFFFF0 else 0, pc := entry,
    mem := fun _ => 0 }

theorem startW_entry : Entry D entry startW := ⟨rfl, by decide, by decide, by decide⟩

theorem startW_pre (T : TokEnv) :
    (NoCompiler.RV32.Sig.spec (sigOf 16) T).pre ((fun _ => 0), fun _ => []) startW := by
  unfold NoCompiler.RV32.Sig.spec NoCompiler.RV32.Sig.Pre
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [sigOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (unfold HasInt; decide)
  · exact rfl
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc
  · intro i j hi; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hi
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc
  · refine ⟨by decide, fun c hc => ?_, stackRegion_io (by decide) (by decide)⟩
    simp [NoCompiler.Typed.Sig.entryCaps, sigOf] at hc

/-- `c.addi sp, 16`, `ret` (the code of `Raise`). With sp = 0xFFFFFFF0 at the entry the result of the
    first instruction is 0, which is not above the top of the region (0xFFFFFFF0) but is below its base
    (0xFFFFFFE0), so there is no `Step`. -/
theorem raise_wrap_not_meets (T : TokEnv) : ¬ Meets Raise.raiseCode D entry T (sigOf 16) :=
  first_stuck T 16 startW_entry (startW_pre T) (i := .iop .addi Reg.sp Reg.sp 16) (len := 2)
    (s₁ := addiSp startW 16) (by decide) rfl (fun P hP => by
      unfold Perm.spOk
      rw [Spec.top_of_stk hP, hP]
      decide)

/-- `c.addi sp, -32`, `ret`. -/
def lowerBelowCode : Code := Code.single 0x42000000 #[0x1101, 0x8082]

/-- Lowering sp by 32 with a 16-byte stack region puts it below the base, so there is no `Step`. -/
theorem lower_below_base_not_meets (T : TokEnv) : ¬ Meets lowerBelowCode D entry T (sigOf 16) :=
  first_stuck T 16 start_entry (start_pre T) (i := .iop .addi Reg.sp Reg.sp (-32)) (len := 2)
    (s₁ := addiSp start (-32)) (by decide) rfl (fun P hP => by
      unfold Perm.spOk
      rw [Spec.top_of_stk hP, hP]
      decide)

/-- info: 'TypedTests.RV32Frame.Stuck.raise_wrap_not_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raise_wrap_not_meets

/-- info: 'TypedTests.RV32Frame.Stuck.lower_below_base_not_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_below_base_not_meets

end Stuck

/-- A byte store into the saved word: the slot is dropped, the load of it is an unknown word, and s0
    is not restored. -/
def byteOverCode : Code :=
  Code.single 0x42000000 #[0x1141, 0xc422, 0x04a3, 0x0001, 0x4422, 0x0141, 0x8082]
def byteOverFn : Fn :=
  { sig := sigOf 16, entry := entry, size := 7, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, F1), (2, { F1 with slots := [(-8, s0V)] }), (4, F1),
      (5, F1.setAny 8 30), (6, T0.setAny 8 30)] }
theorem byte_over_refused : byteOverFn.check byteOverCode = false := by decide +kernel
example : (List.range 6).all (fun k => k == 3 || byteOverFn.instr byteOverCode k) = true := by decide +kernel
example : byteOverFn.instr byteOverCode 6 = false := by decide +kernel

/-- s0 not restored: the `c.lwsp s0, 8(sp)` of `frame` is a `c.nop`. -/
def noRestoreCode : Code := frameCode.setHalf 6 0x0001
def noRestoreFn : Fn :=
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := { F2 with slots := [(-8, s0V), (-4, raV)] }
  let F4 := F3.setReg 8 p
  let F5 := F4.setReg 8 ⟨1, [(1, 0)]⟩
  let F6 := F5.setReg a0 ⟨1, [(1, 0)]⟩
  let F8 := F6.setReg Reg.ra raV
  let F9 := { F8.setReg Reg.sp spV with slots := [] }
  { frame with
    types := [(0, T0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5), (6, F6), (7, F6), (8, F8), (9, F9)] }
theorem no_restore_refused : noRestoreFn.check noRestoreCode = false := by decide +kernel
example : (List.range 9).all (noRestoreFn.instr noRestoreCode) = true := by decide +kernel
example : noRestoreFn.instr noRestoreCode 9 = false := by decide +kernel

/-- The frame larger than `stack`: `frame` with `stack 8`. -/
def tooBigFn : Fn := { frame with sig := sigOf 8 }
theorem too_big_refused : tooBigFn.check frameCode = false := by decide +kernel
example : tooBigFn.instr frameCode 0 = false := by decide +kernel

/-- A word store that may be misaligned: `sw ra, 10(sp)` after `addi sp, sp, -16` is at `sp₀ - 6`. -/
def misalignedCode : Code :=
  Code.single 0x42000000 #[0x1141, 0x2523, 0x0011, 0x0141, 0x8082]
def misalignedFn : Fn :=
  { sig := sigOf 16, entry := entry, size := 5, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, F1), (3, F1), (4, T0)] }
theorem misaligned_refused : misalignedFn.check misalignedCode = false := by decide +kernel
example : misalignedFn.instr misalignedCode 1 = false := by decide +kernel

end TypedTests.RV32Frame
