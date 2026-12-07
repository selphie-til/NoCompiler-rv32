import NoCompiler.RV32.Stop
import NoCompiler.RV32.Image
import TypedTests.RV32Spec

/-
Hand-written, kernel-checked proofs on the results with stops of unit U20a (`Spec.DoneOrStop`,
`VerifiedImgStop`, `MeetsStop`; RV32/Spec.lean, RV32/Sem.lean, RV32/Stop.lean). No checker is involved.

The two-byte function `c.jal stop` (parcel 0x2201, `jal ra, 0x100`) calls a function that never
returns, at a point every run reaches. It meets the empty signature with the stop (`meetsStop`), not
without it (`not_meets`): its run leaves the code at `stop`, not at the entry `ra`. More stops keep the
result (`meetsStop_more`), and with no stops a result with stops is the plain one, both ways: `c.jr ra`
of TypedTests/RV32Spec.lean meets the empty signature with no stops, and `c.jal stop` does not.

Not part of the trusted base: no result depends on this file. The parcel 0x2201 is `c.jal 256` (llvm-mc
`-triple=riscv32 -mattr=+c -show-encoding`, LLVM 23.1.7), as the `fetch` example below checks.
-/
namespace TypedTests.RV32Stop
open NoCompiler.RV32

def entry : Word := 0x42000000

/-- Where `c.jal` goes: a function that never returns (an `abort`), outside the code. -/
def stop : Word := 0x42000100

/-- `c.jal stop`: the whole function. -/
def code : Code := Code.single entry #[0x2201]

def D : Dom := [(entry, 2)]

/-- No parameters, no registers, no capabilities, no constraints. -/
def sig : NoCompiler.Typed.Sig := { params := [], inRegs := [] }

example : code.fetch entry = some ⟨.jal 1 0x100, 2⟩ := by decide

/-- The call links `ra` and goes to `stop`. -/
theorem exec_call (s : State) (hpc : s.pc = entry) :
    exec (.jal 1 0x100) 2 s = some ((s.setReg 1 (s.pc + 2)).setPc stop) := by
  simp only [exec, hpc, jumpTo]
  rfl

/-- The step from the entry, under any permission whose stack region tops at the entry sp. -/
theorem step_call (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) (s : State) (hpc : s.pc = entry) :
    Step code ((Sig.spec sig T).perm a s) s ((s.setReg 1 (s.pc + 2)).setPc stop) :=
  .exec (d := ⟨.jal 1 0x100, 2⟩) (by rw [hpc]; decide) trivial (exec_call s hpc)
    (by
      have hsp : ((s.setReg 1 (s.pc + 2)).setPc stop).reg Reg.sp = s.reg Reg.sp := by
        simp [State.setReg, State.setPc, State.reg, State.upd, Reg.sp]
      rw [hsp]
      exact Spec.spOk_of_bounds (s := s) (n := sig.stack) rfl (Nat.zero_le _) (Nat.le_refl _)
        (Nat.sub_le _ _))
    (Perm.Havoc.refl _ _ _)

/-- `c.jal stop` meets the empty signature with the stop: one step, which cannot get stuck, and the run
    is at `stop`. -/
theorem meetsStop (T : TokEnv) : MeetsStop code D entry T sig [stop] := by
  intro a s he _
  have hpc : s.pc = entry := he.pc
  unfold Exec NoCompiler.Core.Exec
  refine .step (by show D.mem s.pc; rw [hpc]; decide) ⟨_, step_call T a s hpc⟩ (fun s' hs' => ?_)
  cases hs' with
  | exec hf _ hx' _ hh =>
    rw [hpc] at hf
    have hd : code.fetch entry = some ⟨.jal 1 0x100, 2⟩ := by decide
    rw [hd] at hf
    cases hf
    rw [exec_call s hpc] at hx'
    cases hx'
    have hpc' : s'.pc = stop := hh.pc
    exact .done ⟨by show ¬ D.mem s'.pc; rw [hpc']; decide, Or.inr (by rw [hpc']; simp)⟩

/-- ra = 0x100 is outside the code and is not `stop`, sp = 0x40820000 is 16-aligned. -/
def start : State := TypedTests.RV32Spec.start

theorem start_entry : Entry D entry start :=
  ⟨rfl, by decide, by decide, by decide⟩

/-- Without the stop the function does not meet the empty signature: from `start` the run leaves the
    code at `stop`, which is not the entry `ra`. -/
theorem not_meets (T : TokEnv) : ¬ Meets code D entry T sig := by
  intro h
  have hr := h (fun _ => 0, fun _ => []) start start_entry (TypedTests.RV32Spec.start_pre T _)
  unfold Exec NoCompiler.Core.Exec at hr
  cases hr with
  | done hq => exact absurd (show D.mem start.pc by decide) hq.1
  | step _ _ hall =>
    cases hall _ (step_call T _ start rfl) with
    | done hq => exact absurd hq.2.1 (by decide)
    | step hd _ _ => exact absurd hd (by show ¬ D.mem _; decide)

/-- More stops: the result holds with any list that includes `stop`. -/
theorem meetsStop_more (T : TokEnv) : MeetsStop code D entry T sig [0x40803fc0, stop] :=
  MeetsStop.mono (by simp) (meetsStop T)

/-- With no stops, a result with stops is the plain one: `c.jal stop` has none. -/
theorem not_meetsStop_nil (T : TokEnv) : ¬ MeetsStop code D entry T sig [] :=
  fun h => not_meets T (MeetsStop.nil_iff.mp h)

/-- With no stops, a result with stops is the plain one: `c.jr ra` has one, and gives back `Meets`. -/
theorem ret_meetsStop_nil (T : TokEnv) :
    MeetsStop TypedTests.RV32Spec.code TypedTests.RV32Spec.D TypedTests.RV32Spec.entry T
      TypedTests.RV32Spec.sig [] :=
  MeetsStop.nil_iff.mpr (TypedTests.RV32Spec.meets T)

example (T : TokEnv) :
    Meets TypedTests.RV32Spec.code TypedTests.RV32Spec.D TypedTests.RV32Spec.entry T
      TypedTests.RV32Spec.sig :=
  MeetsStop.nil_iff.mp (ret_meetsStop_nil T)

/-- A plain result is a result with stops. -/
example (T : TokEnv) :
    MeetsStop TypedTests.RV32Spec.code TypedTests.RV32Spec.D TypedTests.RV32Spec.entry T
      TypedTests.RV32Spec.sig [stop] :=
  (TypedTests.RV32Spec.meets T).toStop _

/-- The frame and the machine-level theorem apply to a result with stops: leaving `D` on the machine,
    `c.jal stop` is at `stop` or returned. -/
example (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) (s : State) (he : Entry D entry s)
    (hpre : (Sig.spec sig T).pre a s) (hp : Protected code ((Sig.spec sig T).perm a s))
    (hl : code.Loaded s.mem) (t : State) (hr : HwRun D s t) (hf : ¬ D.mem t.pc) :
    (Sig.spec sig T).DoneOrStop [stop] a s t :=
  ((meetsStop T).hw he hpre hp hl (by decide)).2.1 t hr hf

/-- info: 'TypedTests.RV32Stop.meetsStop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms meetsStop

/-- info: 'TypedTests.RV32Stop.not_meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_meets

/-- info: 'TypedTests.RV32Stop.meetsStop_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms meetsStop_more

/-- info: 'TypedTests.RV32Stop.not_meetsStop_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_meetsStop_nil

/-- info: 'TypedTests.RV32Stop.ret_meetsStop_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ret_meetsStop_nil

end TypedTests.RV32Stop
