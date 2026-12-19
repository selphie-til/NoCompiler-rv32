import NoCompiler.RV32.Sem
import NoCompiler.RV32.Image

/-
A hand-written, kernel-checked proof on the RV32 specification (NoCompiler/RV32/Spec.lean and
Sem.lean): the two-byte function `c.jr ra` (parcel 0x8082) meets the empty signature, under
every token meaning. No checker is involved; this tests that the definitions can be proved
about, and what the proof needs from the entry conditions (ra 2-aligned, ra outside the code).

Not part of the trusted base: no result depends on this file. The parcel 0x8082 is `c.jr ra`, that
is `jalr x0, 0(ra)`, as the `fetch` example below checks (encoding from llvm-mc, as in
TypedTests/RV32.lean).
-/
namespace TypedTests.RV32Spec
open NoCompiler.RV32

def entry : Word := 0x42000000

/-- `c.jr ra`: the whole function. -/
def code : Code := Code.single entry #[0x8082]

def D : Dom := [(entry, 2)]

/-- No parameters, no registers, no capabilities, no constraints. -/
def sig : NoCompiler.Typed.Sig := { params := [], inRegs := [] }

example : code.fetch entry = some ⟨.jalr 0 1 0, 2⟩ := by decide

theorem and_clear (x : Word) (h : x.toNat % 2 = 0) : x &&& ~~~1 = x := by
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero =>
    have : x[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [h]
    simp [this]
  | succ n => simp

/-- A jump to an aligned ra clears nothing and links nothing (rd is x0). -/
theorem exec_ret (s : State) (h : aligned (s.reg 1) 2) :
    exec (.jalr 0 1 0) 2 s = some (s.setPc (s.reg 1)) := by
  have hr : (s.reg 1 + (0 : BitVec 12).signExtend 32) &&& ~~~1 = s.reg 1 := by
    have e : (0 : BitVec 12).signExtend 32 = 0 := by decide
    simpa [e] using and_clear (s.reg 1) h
  simp only [exec, State.setReg, hr, jumpTo]
  simp [h]

/-- `c.jr ra` meets the empty signature: it stays inside the code for one step, which
    cannot get stuck, and ends at ra with everything as it was. -/
theorem meets (T : TokEnv) : Meets code D entry T sig := by
  intro ⟨ι, F⟩ s he _
  have hpc : s.pc = entry := he.pc
  have hfetch : code.fetch s.pc = some ⟨.jalr 0 1 0, 2⟩ := by rw [hpc]; decide
  have hx := exec_ret s he.retAligned
  unfold Exec NoCompiler.Core.Exec
  refine .step ?_ ⟨_, .exec hfetch trivial hx ?_ (Perm.Havoc.refl _ _ _)⟩ (fun s' hs' => ?_)
  · show D.mem s.pc
    rw [hpc]; decide
  · -- the return leaves sp at the entry sp, which is the top of the stack region
    exact Spec.spOk_of_bounds (s := s) (n := sig.stack) rfl (Nat.zero_le _) (Nat.le_refl _)
      (Nat.sub_le _ _)
  · cases hs' with
    | exec hf _ hx' _ hh =>
      rw [hfetch] at hf
      cases hf
      rw [hx] at hx'
      cases hx'
      -- the return leaves sp alone: only the bytes of the peripheral window may change, and the
      -- empty signature reads no memory
      have hr' : ∀ r, s'.reg r = s.reg r := fun r => by simp only [State.reg, hh.regs, State.setPc]
      have hpc' : s'.pc = s.reg 1 := hh.pc
      refine .done ⟨by show ¬ D.mem s'.pc; rw [hpc']; exact he.ret, hpc', fun r _ => hr' r, ι, F,
        fun _ _ => rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · exact fun p hp => nomatch hp
      · intro c hc; simp [NoCompiler.Typed.Sig.exitCaps, sig] at hc
      · intro i j hi; simp [NoCompiler.Typed.Sig.exitCaps, sig] at hi
      · intro c hc; simp [NoCompiler.Typed.Sig.fresh, sig] at hc
      · exact fun _ hr _ => hr

/-! ## The statement is not vacuous

Some state is an entry state with the precondition, so `meets` says something; and a signature
the function cannot meet (an exit constraint that is never true) is not met. -/

/-- ra = 0x100 is outside the code, sp = 0x40820000 is 16-aligned. -/
def start : State :=
  { regs := fun r => if r = 1 then 0x100 else if r = 2 then 0x40820000 else 0
    pc := entry, mem := fun _ => 0 }

theorem start_entry : Entry D entry start :=
  ⟨rfl, by decide, by decide, by decide⟩

theorem start_pre (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) :
    (Sig.spec sig T).pre a start := by
  unfold Sig.spec Sig.Pre
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro p hp; simp [sig] at hp
  · exact rfl
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro i j hi; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hi
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro x hx; simp [Spec.stackRegion, Region.mem, sig] at hx

/-- With an exit constraint that is `false`, no run ends well, so the function does not meet it. -/
theorem not_meets_ff (T : TokEnv) :
    ¬ Meets code D entry T { sig with post := .ff } := by
  intro h
  have hr := h (fun _ => 0, fun _ => []) start start_entry (start_pre T _)
  unfold Exec NoCompiler.Core.Exec at hr
  cases hr with
  | done hq => exact absurd (show D.mem start.pc by decide) hq.1
  | step _ _ hall =>
    have hst : Step code ((Sig.spec { sig with post := .ff } T).perm (fun _ => 0, fun _ => []) start)
        start (start.setPc (start.reg 1)) :=
      .exec (d := ⟨.jalr 0 1 0, 2⟩) (by decide) trivial (exec_ret start (by decide))
        (by
          exact Spec.spOk_of_bounds (s := start) (n := sig.stack) rfl (Nat.zero_le _) (Nat.le_refl _)
            (Nat.sub_le _ _))
        (Perm.Havoc.refl _ _ _)
    cases hall _ hst with
    | done hq =>
      obtain ⟨_, _, ι', F', _, _, hp, _⟩ := hq.2
      exact Bool.false_ne_true hp
    | step hd _ _ => exact absurd hd (by show ¬ D.mem _; decide)

/-- info: 'TypedTests.RV32Spec.meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meets

/-- info: 'TypedTests.RV32Spec.not_meets_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_meets_ff

end TypedTests.RV32Spec
