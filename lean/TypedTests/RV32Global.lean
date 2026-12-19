import NoCompiler.RV32.Sound.Basic
import NoCompiler.RV32.Image
import TypedTests.RV32Spec

/-
What the RV32 model says of a global variable since unit U15a (docs/rv32/u15-globals-design.md, (h1)):
the region of a constant-range capability (`Cap.constRange`, the way a signature names a global
variable) is shared (`Sig.sharedRegions`, `Perm.sh`), and every byte of it may take any value after
every step (`Perm.Havoc`). Another task or an interrupt handler may write the variable between any two
instructions (the tick interrupt writes `xTickCount`), and the theorem covers those runs instead of
assuming that nothing else writes it.

* `Twice.twice_not_meets`: a function that reads the word of `xTickCount` (`0x40809024`, borrowed
  read-only with a constant range) twice and, when the two values differ, loads from address 0
  (outside every permission) does not meet its signature. A run in which the variable changes between
  the two reads gets stuck at the load. Before U15a the borrowed range was memory that only the
  function could change, the two reads agreed, the load was never reached, and the function met its
  signature.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Global
open NoCompiler.RV32

namespace Twice

def entry : Word := 0x42000000

/-- `lui a5, 0x40809`, `c.lw a0, 36(a5)`, `c.lw a1, 36(a5)`, `beq a0, a1, 8`, `lw a2, 0(zero)`,
    `ret` (encodings from llvm-mc 23, `-triple=riscv32 -mattr=+c`). -/
def code : Code :=
  Code.single entry #[0x97b7, 0x4080, 0x53c8, 0x53cc, 0x0463, 0x00b5, 0x2603, 0x0000, 0x8082]

def D : Dom := [(entry, 18)]

example : code.fetch 0x42000000 = some ⟨.lui 15 0x40809, 4⟩ := by decide
example : code.fetch 0x42000004 = some ⟨.load .lw 10 15 36, 2⟩ := by decide
example : code.fetch 0x42000006 = some ⟨.load .lw 11 15 36, 2⟩ := by decide
example : code.fetch 0x42000008 = some ⟨.branch .beq 10 11 8, 4⟩ := by decide
example : code.fetch 0x4200000c = some ⟨.load .lw 12 0 0, 4⟩ := by decide
example : code.fetch 0x42000010 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- `borrow 1082167332 ↦ bytes[4] ro`: the 4 bytes of `xTickCount`, as `global xTickCount ro` expands. -/
def gBytes : NoCompiler.Typed.BytesCap := { base := .lit 1082167332, len := .lit 4, mode := .ro }

def gBorrow : NoCompiler.Typed.Borrow := { cap := { kind := .bytes gBytes }, outFields := [] }

/-- `fn twice []  global xTickCount ro  stack 0`. -/
def sig : NoCompiler.Typed.Sig := { params := [], inRegs := [], borrow := [gBorrow] }

/-- The capability is a constant range: its region is shared. -/
example : Cap.constRange gBorrow.cap = true := by decide

theorem regions_eq (ι : NoCompiler.Typed.Val) (F : TokFp) :
    Cap.regions ι F ({ kind := .bytes gBytes } : NoCompiler.Typed.Cap) = [⟨0x40809024, 4⟩] := by
  simp [Cap.regions, gBytes, BytesCap.region, NoCompiler.Typed.Constr.eval,
    NoCompiler.Typed.IExpr.eval, NoCompiler.Typed.IExpr.lit]

/-- The entry state: every register but ra and sp is 0, and so is all of memory. -/
def start : State :=
  { regs := fun r => if r = 1 then 0x4200c000 else if r = 2 then 0x40820000 else 0, pc := entry,
    mem := fun _ => 0 }

theorem start_entry : Entry D entry start := ⟨rfl, by decide, by decide, by decide⟩

theorem perm_rd (T : TokEnv) (s : State) :
    ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) s).rd = [⟨0x40809024, 4⟩] := by
  show Sig.readRegions sig (fun _ => 0) (fun _ => []) = _
  simp only [Sig.readRegions, NoCompiler.Typed.Sig.entryCaps, sig, gBorrow, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  rw [List.filter_cons_of_pos (by simp [NoCompiler.Typed.Cap.exclusive, gBytes])]
  simp [regions_eq]

theorem perm_wr (T : TokEnv) (s : State) :
    ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) s).wr = [] := by
  show Sig.writeRegions sig (fun _ => 0) (fun _ => []) = _
  simp [Sig.writeRegions, NoCompiler.Typed.Sig.entryCaps, sig, gBorrow,
    NoCompiler.Typed.Cap.exclusive, gBytes]

theorem perm_sh (T : TokEnv) (s : State) :
    ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) s).sh = [⟨0x40809024, 4⟩] := by
  show Sig.sharedRegions sig (fun _ => 0) (fun _ => []) = _
  simp only [Sig.sharedRegions, NoCompiler.Typed.Sig.entryCaps, sig, gBorrow, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  rw [List.filter_cons_of_pos (by decide)]
  simp [regions_eq]

theorem start_pre (T : TokEnv) : (Sig.spec sig T).pre ((fun _ => 0), fun _ => []) start := by
  have hcap : ∀ c ∈ sig.entryCaps, c = { kind := .bytes gBytes } := by
    intro c hc; simpa [NoCompiler.Typed.Sig.entryCaps, sig, gBorrow] using hc
  have hfp : ∀ c ∈ sig.entryCaps, ∀ x, Cap.fp (fun _ => 0) (fun _ => []) c x →
      (x - 0x40809024).toNat < 4 := by
    intro c hc x hx
    rw [hcap c hc] at hx
    obtain ⟨r, hr, hm⟩ := hx
    rw [regions_eq] at hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hm
  unfold Sig.spec Sig.Pre
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro p hp; simp [sig] at hp
  · intro c hc _
    rw [hcap c hc]
    simp [gBytes, NoCompiler.Typed.IExpr.eval, NoCompiler.Typed.IExpr.lit]
  · intro i j hi hj hne
    have hl : sig.entryCaps.length = 1 := by simp [NoCompiler.Typed.Sig.entryCaps, sig]
    omega
  · intro c hc x _ hm
    simp [Spec.stackRegion, Region.mem, sig] at hm
  · intro c hc x hx hio
    have h1 := hfp c hc x hx
    have h2 : (x - 0x60000000).toNat < 0xD0000 := hio
    bv_omega
  · intro x hx; simp [Spec.stackRegion, Region.mem, sig] at hx

/-- The states of the run. `s2'` is what `Step` allows after the first read: the low byte of the
    variable has become 1 (the tick interrupt wrote it). -/
def s1 : State := (start.setReg 15 ((0x40809 : BitVec 20).setWidth 32 <<< 12)).setPc
  (start.pc + BitVec.ofNat 32 4)
def s2 : State := (s1.setReg 10 (loadVal .lw s1.mem (ea s1 15 36))).setPc (s1.pc + BitVec.ofNat 32 2)
def s2' : State := { s2 with mem := fun x => if x = 0x40809024 then 1 else s2.mem x }
def s3 : State :=
  (s2'.setReg 11 (loadVal .lw s2'.mem (ea s2' 15 36))).setPc (s2'.pc + BitVec.ofNat 32 2)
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

/-- A read of the variable is allowed: its 4 bytes are in the borrowed range. -/
theorem read_ok (T : TokEnv) (s : State) (hs : ea s 15 36 = 0x40809024) :
    InstrOk ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) start) (.load .lw 10 15 36) s ∧
    InstrOk ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) start) (.load .lw 11 15 36) s := by
  have h : ∀ i, i < 4 → ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) start).readableAt
      (s.reg Reg.sp) (ea s 15 36 + BitVec.ofNat 32 i) := by
    intro i hi
    refine Or.inl ⟨⟨0x40809024, 4⟩, ?_, ?_⟩
    · rw [perm_rd, perm_wr]; simp
    · rw [hs]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> unfold Region.mem <;> decide
  exact ⟨Or.inl h, Or.inl h⟩

/-- **The function does not meet its signature.** In the run in which `xTickCount` changes from 0 to
    1 between the two reads, the branch falls through to the load from address 0, which no permission
    allows: the run is stuck inside the code. -/
theorem twice_not_meets (T : TokEnv) : ¬ Meets code D entry T sig := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((Sig.spec sig T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 0 := rfl
  have r1 := next_step hr (by decide) (s' := s1)
    (.exec (d := ⟨.lui 15 0x40809, 4⟩) (by decide) trivial rfl (spOk hP (by decide))
      (Perm.Havoc.refl _ _ _))
  have r2 := next_step r1 (by decide) (s' := s2')
    (.exec (d := ⟨.load .lw 10 15 36, 2⟩) (by decide) (read_ok T s1 (by decide)).1 rfl
      (spOk hP (by decide))
      ⟨rfl, rfl, fun x _ _ _ hsh => by
        show (if x = 0x40809024 then 1 else s2.mem x) = s2.mem x
        by_cases hx : x = 0x40809024
        · exact absurd ⟨⟨0x40809024, 4⟩, by rw [perm_sh]; simp, by rw [hx]; unfold Region.mem; decide⟩ hsh
        · exact ite_eq_right_iff.2 (fun e => absurd e hx)⟩)
  have r3 := next_step r2 (by decide) (s' := s3)
    (.exec (d := ⟨.load .lw 11 15 36, 2⟩) (by decide) (read_ok T s2' (by decide)).2 rfl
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
      · rcases hok 0 (by decide) with ⟨r, hr, hm⟩ | ⟨hm, -⟩
        · rw [perm_rd, perm_wr] at hr
          simp only [List.append_nil, List.mem_singleton] at hr
          subst hr
          exact absurd hm (by unfold Region.mem; decide)
        · rw [hP] at hm
          simp [Spec.stackRegion, Region.mem, sig] at hm
      · exact absurd (hok 0 (by decide)) (by unfold ioMem Region.mem; decide)

/-- info: 'TypedTests.RV32Global.Twice.twice_not_meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twice_not_meets

end Twice

end TypedTests.RV32Global
