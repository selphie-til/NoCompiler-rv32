import NoCompiler.RV32.Adequacy
import TypedTests.RV32Spec

/-
A kernel-checked use of `VerifiedImg.hw` (NoCompiler/RV32/Adequacy.lean) on the function of
TypedTests/RV32Spec.lean: the two-byte `c.jr ra`. From a state that has the code in memory
(`Code.Loaded`) and meets the entry conditions, the hardware run (`HwRun`, which fetches from
memory) exists, ends outside the code at the entry `ra`, and satisfies `Spec.Done` there; no
hardware run is stuck inside the code; none stays in it forever.

Not part of the trusted base: no result depends on this file.
-/
namespace TypedTests.RV32Adequacy
open NoCompiler.RV32
open TypedTests.RV32Spec (code D entry sig meets exec_ret)

/-- The entry state of `RV32Spec.start`, with the two code bytes (0x8082, little-endian) in
    memory. -/
def start : State :=
  { regs := fun r => if r = 1 then 0x100 else if r = 2 then 0x40820000 else 0
    pc := entry
    mem := fun x => if x = entry then 0x82 else if x = entry + 1 then 0x80 else 0 }

theorem start_entry : Entry D entry start :=
  ⟨rfl, by decide, by decide, by decide⟩

theorem start_pre (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) :
    (Sig.spec sig T).pre a start := by
  unfold Sig.spec Sig.Pre
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [sig] at hp
  · exact rfl
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro i j hi; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hi
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · refine ⟨Nat.zero_le _, fun c hc => ?_, fun x hx => ?_⟩
    · simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
    · simp [Spec.stackRegion, Region.mem, sig] at hx

theorem loaded : code.Loaded start.mem := by
  intro g hg
  have hg' : g = ⟨entry, #[0x8082]⟩ := by simpa [code, Code.single] using hg
  subst hg'
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  show read16 start.mem (entry + BitVec.ofNat 32 0) = 0x8082
  decide

theorem aligned_base : code.Aligned := by decide

/-- No capability and no stack: nothing is writable but the peripheral window, which the code
    misses. -/
theorem prot (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) (s : State) :
    Protected code ((Sig.spec sig T).perm a s) := by
  rintro x (⟨r, hr, hm⟩ | hm | hm | ⟨r, hr, hm⟩)
  · simp [Spec.perm, Sig.spec, Sig.writeRegions, NoCompiler.Typed.Sig.entryCaps, sig] at hr
  · exact absurd hm (by simp [Spec.perm, Sig.spec, sig, Spec.stackRegion, Region.mem])
  · rintro ⟨g, hg, hgm⟩
    simp only [code, Code.single, List.mem_singleton] at hg
    subst hg
    change (x - 0x42000000).toNat < 2 * 1 at hgm
    change (x - 0x60000000).toNat < 0xD0000 at hm
    bv_omega
  · simp [Spec.perm, Sig.spec, Sig.sharedRegions, NoCompiler.Typed.Sig.entryCaps, sig] at hr

/-- The run the machine takes: one step, from the fetch of 0x8082 in memory to ra. -/
theorem run : HwRun D start (start.setPc (start.reg 1)) := by
  refine .step (by decide) (.exec (d := ⟨.jalr 0 1 0, 2⟩) (by decide) (by decide)
    (exec_ret start (by decide))) .refl

/-- The hardware runs of `c.jr ra` from `start` end in `Done`, are never stuck in the code,
    and terminate; and one such run exists, so the statement is not vacuous. -/
theorem hw (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) :
    (∀ t, HwRun D start t → D.mem t.pc →
      (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step code ((Sig.spec sig T).perm a start) t t') ∧
    (∀ t, HwRun D start t → ¬ D.mem t.pc → (Sig.spec sig T).Done a start t) ∧
    ¬ ∃ f : Nat → State, f 0 = start ∧ ∀ n, D.mem (f n).pc ∧ HwStep (f n) (f (n + 1)) :=
  VerifiedImg.hw (meets T) start_entry (start_pre T a) (prot T a start) loaded aligned_base

/-- The run above ends at ra, in `Done`. -/
theorem run_done (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) :
    ((Sig.spec sig T).Done a start (start.setPc (start.reg 1))) :=
  (hw T a).2.1 _ run (by decide)

/-- info: 'TypedTests.RV32Adequacy.hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hw

/-- info: 'TypedTests.RV32Adequacy.run_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_done

/-- info: 'NoCompiler.RV32.VerifiedImg.hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedImg.hw

end TypedTests.RV32Adequacy
