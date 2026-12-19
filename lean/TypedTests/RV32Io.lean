import NoCompiler.RV32.Sound.Basic
import NoCompiler.RV32.Image
import TypedTests.RV32Spec

/-
What the RV32 model says of the peripheral window since unit U14a (docs/rv32/u14-periph-design.md):
`Step` lets a load read a word of the window, and every byte of the window may take any value after
every step (`Perm.Havoc`), so a peripheral register is not memory that keeps its value.

* `Twice.twice_not_meets`: a function that reads the same word of the window twice and, when the two
  values differ, loads from address 0 (outside every permission) does not meet the empty signature.
  A run in which the register changes between the two reads gets stuck at the load. In a model where
  the window is ordinary memory that keeps its value (a borrowed read-only range, as the `.ann` of the
  design's "抜け道" section gave), the two reads agree, the load is never reached, and the function
  would meet its signature.
* `Hatch.hatch_pre_false`: that `.ann`'s signature (`borrow t ↦ bytes[80] ro`, `where t = 1611352064`,
  `0x600B4800`, EFUSE0) has no entry state: `Sig.Pre` says that no capability meets the window, so a
  `Meets` for it would be vacuous, and `safe prove` refuses it with `[sig]` (no witness).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Io
open NoCompiler.RV32

instance (x : Word) : Decidable (ioMem x) :=
  inferInstanceAs (Decidable ((x - ioWindow.base).toNat < ioWindow.size))

/-! ## Two reads of one register -/
namespace Twice

def entry : Word := 0x42000000

/-- `lui a5, 0x60000`, `c.lw a0, 0(a5)`, `c.lw a1, 0(a5)`, `beq a0, a1, 8`, `lw a2, 0(zero)`, `ret`
    (encodings from llvm-mc 23, `-triple=riscv32 -mattr=+c`). -/
def code : Code :=
  Code.single entry #[0x07b7, 0x6000, 0x4388, 0x438c, 0x0463, 0x00b5, 0x2603, 0x0000, 0x8082]

def D : Dom := [(entry, 18)]

example : code.fetch 0x42000000 = some ⟨.lui 15 0x60000, 4⟩ := by decide
example : code.fetch 0x42000004 = some ⟨.load .lw 10 15 0, 2⟩ := by decide
example : code.fetch 0x42000006 = some ⟨.load .lw 11 15 0, 2⟩ := by decide
example : code.fetch 0x42000008 = some ⟨.branch .beq 10 11 8, 4⟩ := by decide
example : code.fetch 0x4200000c = some ⟨.load .lw 12 0 0, 4⟩ := by decide
example : code.fetch 0x42000010 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- The empty signature: no parameters, no capabilities, no stack. -/
def sig : NoCompiler.Typed.Sig := { params := [], inRegs := [] }

/-- The entry state: every register but ra and sp is 0, and so is all of memory. -/
def start : State :=
  { regs := fun r => if r = 1 then 0x4200c000 else if r = 2 then 0x40820000 else 0, pc := entry,
    mem := fun _ => 0 }

theorem start_entry : Entry D entry start := ⟨rfl, by decide, by decide, by decide⟩

theorem start_pre (T : TokEnv) : (Sig.spec sig T).pre ((fun _ => 0), fun _ => []) start := by
  unfold Sig.spec Sig.Pre
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro p hp; simp [sig] at hp
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro i j hi; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hi
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro c hc; simp [NoCompiler.Typed.Sig.entryCaps, sig] at hc
  · intro x hx; simp [Spec.stackRegion, Region.mem, sig] at hx

/-- The states of the run. `s2'` is what `Step` allows after the first read: the byte at
    `0x60000000` has become 1 (the register changed). -/
def s1 : State := (start.setReg 15 ((0x60000 : BitVec 20).setWidth 32 <<< 12)).setPc
  (start.pc + BitVec.ofNat 32 4)
def s2 : State := (s1.setReg 10 (loadVal .lw s1.mem (ea s1 15 0))).setPc (s1.pc + BitVec.ofNat 32 2)
def s2' : State := { s2 with mem := fun x => if x = 0x60000000 then 1 else s2.mem x }
def s3 : State := (s2'.setReg 11 (loadVal .lw s2'.mem (ea s2' 15 0))).setPc (s2'.pc + BitVec.ofNat 32 2)
def s4 : State := s3.setPc (s3.pc + BitVec.ofNat 32 4)

/-- Run a step of the code from a state. -/
theorem next_step {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s s' : State}
    (h : Exec c P D Q s) (hd : D.mem s.pc) (hs : Step c P s s') : Exec c P D Q s' := by
  unfold Exec NoCompiler.Core.Exec at h ⊢
  cases h with
  | done hq => exact absurd hd hq.1
  | step _ _ hall => exact hall _ hs

/-- sp stays at the entry sp, the top of the (empty) stack region. -/
theorem spOk {P : Perm} (hP : P.stk = Spec.stackRegion start 0) {s : State}
    (hs : s.reg Reg.sp = start.reg Reg.sp) : P.spOk (s.reg Reg.sp) :=
  Spec.spOk_of_bounds hP (Nat.zero_le _) (by rw [hs]; exact Nat.le_refl _) (by rw [hs]; omega)

/-- The word at `0x60000000` is a word of the window. -/
theorem word_io : ∀ i, i < 4 → ioMem ((0x60000000 : Word) + BitVec.ofNat 32 i) := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **The function does not meet the empty signature.** In the run in which the register at
    `0x60000000` changes from 0 to 1 between the two reads, the branch falls through to the load from
    address 0, which no permission allows: the run is stuck inside the code. -/
theorem twice_not_meets (T : TokEnv) : ¬ Meets code D entry T sig := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 0 := rfl
  have r1 := next_step hr (by decide) (s' := s1)
    (.exec (d := ⟨.lui 15 0x60000, 4⟩) (by decide) trivial rfl (spOk hP (by decide))
      (Perm.Havoc.refl _ _ _))
  have r2 := next_step r1 (by decide) (s' := s2')
    (.exec (d := ⟨.load .lw 10 15 0, 2⟩) (by decide) (Or.inr ⟨rfl, word_io⟩) rfl
      (spOk hP (by decide))
      ⟨rfl, rfl, fun x _ _ hio _ => by
        show (if x = 0x60000000 then 1 else s2.mem x) = s2.mem x
        by_cases hx : x = 0x60000000
        · exact absurd (hx ▸ word_io 0 (by decide)) hio
        · exact ite_eq_right_iff.2 (fun e => absurd e hx)⟩)
  have r3 := next_step r2 (by decide) (s' := s3)
    (.exec (d := ⟨.load .lw 11 15 0, 2⟩) (by decide) (Or.inr ⟨rfl, word_io⟩) rfl
      (spOk hP (by decide)) (Perm.Havoc.refl _ _ _))
  have hb : exec (.branch .beq 10 11 8) 4 s3 = some s4 := by
    have hne : evalBr .beq (s3.reg 10) (s3.reg 11) = false := by decide
    simp only [exec, hne]
    rfl
  have r4 := next_step r3 (by decide) (s' := s4)
    (.exec (d := ⟨.branch .beq 10 11 8, 4⟩) (by decide) trivial hb (spOk hP (by decide))
      (Perm.Havoc.refl _ _ _))
  unfold Exec NoCompiler.Core.Exec at r4
  cases r4 with
  | done hq => exact absurd (show D.mem s4.pc by decide) hq.1
  | step _ hex _ =>
    obtain ⟨s', hs⟩ := hex
    cases hs with
    | exec hf hok _ _ _ =>
      have hf' : code.fetch s4.pc = some ⟨.load .lw 12 0 0, 4⟩ := by decide
      rw [hf'] at hf
      cases hf
      rcases hok with hok | ⟨-, hok⟩
      · rcases hok 0 (by decide) with ⟨r, hr, -⟩ | ⟨hm, -⟩
        · simp [Spec.perm, Sig.spec, Sig.readRegions, Sig.writeRegions,
            NoCompiler.Typed.Sig.entryCaps, sig] at hr
        · rw [hP] at hm
          simp [Spec.stackRegion, Region.mem, sig] at hm
      · exact absurd (hok 0 (by decide)) (by decide)

/-- info: 'TypedTests.RV32Io.Twice.twice_not_meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twice_not_meets

end Twice

/-! ## The hatch is closed -/
namespace Hatch

/-- `fn efuse_hal_get_minor_chip_version [t]  borrow t ↦ bytes[80] ro  where t = 1611352064
    out a0: int  stack 0` (the `out` does not matter here). -/
def hatchBorrow : NoCompiler.Typed.Borrow :=
  { cap := { kind := .bytes { base := .var 0, len := .lit 80, mode := .ro } }, outFields := [] }

def hatchSig : NoCompiler.Typed.Sig :=
  { params := [0], inRegs := [], borrow := [hatchBorrow], pre := .eq (.var 0) (.lit 1611352064) }

/-- No entry state satisfies the signature's precondition: the borrowed range starts at `0x600B4800`,
    a byte of the peripheral window, and `Sig.Pre` keeps every capability off the window. -/
theorem hatch_pre_false (T : TokEnv) :
    ¬ ∃ (a : NoCompiler.Typed.Val × TokFp) (s : State), (Sig.spec hatchSig T).pre a s := by
  rintro ⟨⟨ι, F⟩, s, hpre⟩
  obtain ⟨-, hp, -, -, -, -, hcio, -⟩ := hpre
  have ht : ι 0 = 1611352064 := by
    simpa [hatchSig, NoCompiler.Typed.Constr.holds, NoCompiler.Typed.Constr.eval,
      NoCompiler.Typed.IExpr.eval, NoCompiler.Typed.IExpr.var, NoCompiler.Typed.IExpr.lit] using hp
  have hc : hatchBorrow.cap ∈ hatchSig.entryCaps := by
    simp [NoCompiler.Typed.Sig.entryCaps, hatchSig]
  refine hcio _ hc 0x600B4800 ⟨BytesCap.region ι { base := .var 0, len := .lit 80, mode := .ro }, ?_, ?_⟩ (by decide)
  · simp [Cap.regions, hatchBorrow, NoCompiler.Typed.Constr.eval]
  · simp [BytesCap.region, Region.mem, NoCompiler.Typed.IExpr.eval, NoCompiler.Typed.IExpr.var,
      NoCompiler.Typed.IExpr.lit, ht]

/-- info: 'TypedTests.RV32Io.Hatch.hatch_pre_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms hatch_pre_false

end Hatch

end TypedTests.RV32Io
