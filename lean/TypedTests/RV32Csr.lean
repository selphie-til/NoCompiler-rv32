import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Io
import TypedTests.RV32IoLoad

/-
CSR instructions in the checker (docs/rv32/u19-zicsr-design.md). Since unit U19a the model decodes
them, `InstrOk` allows a read of a CSR of `csrRead` and a write of one of `csrWrite`, and every CSR
may take any value after every step (`Perm.Havoc` says nothing of `State.csr`).

* `Twice.twice_not_meets`: a function that reads `cycle` twice and, when the two values differ, loads
  from address 0 (outside every permission) does not meet the empty signature. A run in which the CSR
  changes between the two reads gets stuck at the load. This is what makes a CSR read a fresh unknown
  word in the checker, every time.
* (unit U19b) The checker accepts a CSR instruction that reads a CSR of `csrRead` and writes none
  (`csrReadOnly`); the destination is a fresh unknown word. Hand-written (llvm-mc 23,
  `-triple=riscv32 -mattr=+c,+zicsr`): `csrr a0, mstatus` (accepted, `Meets` from `check_sound`); two
  reads of `cycle` whose difference is claimed to be 0 (refused at `ret`); a read of `mnxti`
  (`0x345`, not in `csrRead`: refused); a `csrrs` with `rs1 ≠ x0`, which writes `cycle` (refused).
* (unit U19c) The checker also accepts a write of `mintthresh` (`csrOk`: the CSR clause of
  `InstrOk`). `csrw mintthresh, a0` (the bytes of `vPortClearInterruptMaskFromISR` without its
  `nop`s) is accepted, `Meets` from `check_sound`; a write of `mtvec` or `pmpcfg0` is refused.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Csr
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

/-! ## Two reads of one CSR, in the model -/
namespace Twice
open TypedTests.RV32Io.Twice (entry D start start_entry start_pre next_step spOk)

/-- `rdcycle a0` (`csrrs a0, cycle, x0`), `rdcycle a1`, `beq a0, a1, 8`, `lw a2, 0(zero)`, `ret`. -/
def code : Code :=
  Code.single entry #[0x2573, 0xc000, 0x25f3, 0xc000, 0x0463, 0x00b5, 0x2603, 0x0000, 0x8082]

example : code.fetch 0x42000000 = some ⟨.csr .rs 10 (.reg 0) 0xC00, 4⟩ := by decide
example : code.fetch 0x42000004 = some ⟨.csr .rs 11 (.reg 0) 0xC00, 4⟩ := by decide
example : code.fetch 0x42000008 = some ⟨.branch .beq 10 11 8, 4⟩ := by decide
example : code.fetch 0x4200000c = some ⟨.load .lw 12 0 0, 4⟩ := by decide
example : code.fetch 0x42000010 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- The states of the run. `s1'` is what `Step` allows after the first read: every CSR has become 1
    (the counter counted). -/
def s1 : State := (start.setReg 10 (start.csr 0xC00)).setPc (start.pc + BitVec.ofNat 32 4)
def s1' : State := { s1 with csr := fun _ => 1 }
def s2 : State := (s1'.setReg 11 (s1'.csr 0xC00)).setPc (s1'.pc + BitVec.ofNat 32 4)
def s3 : State := s2.setPc (s2.pc + BitVec.ofNat 32 4)

/-- **The function does not meet the empty signature.** In the run in which `cycle` changes from 0
    to 1 between the two reads, the branch falls through to the load from address 0, which no
    permission allows: the run is stuck inside the code. -/
theorem twice_not_meets (T : TokEnv) : ¬ Meets code D entry T RV32Io.Twice.sig := by
  intro h
  have hr := h ((fun _ => 0), fun _ => []) start start_entry (start_pre T)
  have hP : ((NoCompiler.RV32.Sig.spec RV32Io.Twice.sig T).perm ((fun _ => 0), fun _ => []) start).stk =
      Spec.stackRegion start 0 := rfl
  have r1 := next_step hr (by decide) (s' := s1')
    (.exec (d := ⟨.csr .rs 10 (.reg 0) 0xC00, 4⟩) (by decide) ⟨fun _ => by decide, fun h => absurd h (by decide)⟩ rfl (spOk hP (by decide))
      ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩)
  have r2 := next_step r1 (by decide) (s' := s2)
    (.exec (d := ⟨.csr .rs 11 (.reg 0) 0xC00, 4⟩) (by decide) ⟨fun _ => by decide, fun h => absurd h (by decide)⟩ rfl (spOk hP (by decide))
      (Perm.Havoc.refl _ _ _))
  have hb : exec (.branch .beq 10 11 8) 4 s2 = some s3 := by
    have hne : evalBr .beq (s2.reg 10) (s2.reg 11) = false := by decide
    simp only [exec, hne]
    rfl
  have r3 := next_step r2 (by decide) (s' := s3)
    (.exec (d := ⟨.branch .beq 10 11 8, 4⟩) (by decide) trivial hb (spOk hP (by decide))
      (Perm.Havoc.refl _ _ _))
  unfold Exec NoCompiler.Core.Exec at r3
  cases r3 with
  | done hq => exact absurd (show D.mem s3.pc by decide) hq.1
  | step _ hex _ =>
    obtain ⟨s', hs⟩ := hex
    cases hs with
    | exec hf hok _ _ _ =>
      have hf' : code.fetch s3.pc = some ⟨.load .lw 12 0 0, 4⟩ := by decide
      rw [hf'] at hf
      cases hf
      rcases hok with hok | ⟨-, hok⟩
      · rcases hok 0 (by decide) with ⟨r, hr, -⟩ | ⟨hm, -⟩
        · simp [Spec.perm, NoCompiler.RV32.Sig.spec, NoCompiler.RV32.Sig.readRegions,
            NoCompiler.RV32.Sig.writeRegions,
            NoCompiler.Typed.Sig.entryCaps, RV32Io.Twice.sig] at hr
        · rw [hP] at hm
          simp [Spec.stackRegion, Region.mem, RV32Io.Twice.sig] at hm
      · exact absurd (hok 0 (by decide)) (by decide)

/-- info: 'TypedTests.RV32Csr.Twice.twice_not_meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twice_not_meets

end Twice

/-! ## The read rule (unit U19b) -/
open TypedTests.RV32IoLoad (sigOut E0)

/-- `csrr a0, mstatus`, `ret`. -/
def mstatusCode : Code := Code.single 0x42000000 #[0x2573, 0x3000, 0x8082]

example : mstatusCode.fetch 0x42000000 = some ⟨.csr .rs a0 (.reg 0) 0x300, 4⟩ := by decide

def mstatusFn : Fn :=
  { sig := sigOut .tt, entry := 0x42000000, size := 3, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, (E0.setReg a0 (.var 30)).addFacts (word 30))] }

theorem mstatus_check : mstatusFn.check mstatusCode = true := by decide +kernel

/-- A function that returns `mstatus` meets its signature (safety only). -/
theorem mstatus_meets (T : TokEnv) :
    Meets mstatusCode [(0x42000000, 6)] 0x42000000 T (sigOut .tt) :=
  mstatusFn.check_sound mstatusCode T mstatus_check rfl

/-- info: 'TypedTests.RV32Csr.mstatus_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mstatus_meets

/-- `rdcycle a1`, `rdcycle a0`, `c.sub a0, a1`, `ret`. -/
def twiceCode : Code := Code.single 0x42000000 #[0x25f3, 0xc000, 0x2573, 0xc000, 0x8d0d, 0x8082]

example : twiceCode.fetch 0x42000004 = some ⟨.csr .rs a0 (.reg 0) 0xC00, 4⟩ := by decide
example : twiceCode.fetch 0x42000008 = some ⟨.rop .sub a0 a0 a1, 2⟩ := by decide

def twiceTypes : List (Nat × Ty) :=
  let S2 := (E0.setReg a1 (.var 30)).addFacts (word 30)
  let S4 := (S2.setReg a0 (.var 31)).addFacts (word 31)
  [(0, E0), (2, S2), (4, S4), (5, S4.setReg a0 ((IExpr.var 31).sub (.var 30)))]

/-- `out a0: int(r)` with `r` the exit value, and `out a0: int(0)`. -/
def twiceWith (out : IExpr) : Fn :=
  { sig := { params := [], inRegs := [], outVars := [20], outRegs := [(a0, out)] }, entry := 0x42000000,
    size := 6, regVar := keptVars, types := twiceTypes, fresh := 30 }

theorem twice_check : (twiceWith (.var 20)).check twiceCode = true := by decide +kernel

/-- Refused: the two reads are two fresh words, so their difference is not 0. -/
example : (twiceWith (.lit 0)).check twiceCode = false := by decide +kernel
example : (twiceWith (.lit 0)).instr twiceCode 4 = true := by decide +kernel
example : (twiceWith (.lit 0)).instr twiceCode 5 = false := by decide +kernel

/-- `csrr a0, 0x345` (`mnxti`, whose read claims an interrupt; not in `csrRead`), `ret`. -/
def mnxtiCode : Code := Code.single 0x42000000 #[0x2573, 0x3450, 0x8082]

example : mnxtiCode.fetch 0x42000000 = some ⟨.csr .rs a0 (.reg 0) 0x345, 4⟩ := by decide

/-- Refused at the read: the rule table has no rule for it. -/
example : mstatusFn.check mnxtiCode = false := by decide +kernel
example : mstatusFn.instr mnxtiCode 0 = false := by decide +kernel
example : (Instr.csr .rs a0 (.reg 0) 0x345).effect = .reject := by decide

/-- The read rule on the encoding: `csrrs` and `csrrc` with `rs1 = x0` and `csrrsi`, `csrrci` with
    immediate 0 read without writing; with `rs1 ≠ x0` (even one that holds 0) or a nonzero immediate
    they write, and a CSR of `csrRead` that is not in `csrWrite`, such as `cycle`, is not written. -/
example : (Instr.csr .rs a0 (.reg 0) 0xC00).effect = .write a0 .any := by decide
example : (Instr.csr .rc a0 (.reg 0) 0xFB1).effect = .write a0 .any := by decide
example : (Instr.csr .rs a0 (.imm 0) 0xF14).effect = .write a0 .any := by decide
example : (Instr.csr .rs a0 (.reg a1) 0xC00).effect = .reject := by decide
example : (Instr.csr .rs a0 (.imm 8) 0x300).effect = .reject := by decide

/-! ## Writes of `mintthresh` (unit U19c) -/

/-- `csrw mintthresh, a0` (`csrrw x0, 0x347, a0`), `ret`. -/
def clearCode : Code := Code.single 0x42000000 #[0x1073, 0x3475, 0x8082]

example : clearCode.fetch 0x42000000 = some ⟨.csr .rw 0 (.reg a0) 0x347, 4⟩ := by decide

/-- `in a0: int(v)`: any value may be written. -/
def clearFn : Fn :=
  let E : Ty := ⟨[(a0, .var 0)] ++ keptTy, [], .search, [], false, none⟩
  { sig := { params := [0], inRegs := [(a0, .var 0)] }, entry := 0x42000000, size := 3,
    regVar := keptVars, fresh := 30, types := [(0, E), (2, E)] }

theorem clear_check : clearFn.check clearCode = true := by decide +kernel

/-- A function that writes its argument to `mintthresh` meets its signature (safety only). -/
theorem clear_meets (T : TokEnv) :
    Meets clearCode [(0x42000000, 6)] 0x42000000 T { params := [0], inRegs := [(a0, .var 0)] } :=
  clearFn.check_sound clearCode T clear_check rfl

/-- info: 'TypedTests.RV32Csr.clear_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clear_meets

/-- `csrw mtvec, a0` (the trap vector), `ret`; `csrw pmpcfg0, a0` (memory protection), `ret`. -/
def mtvecCode : Code := Code.single 0x42000000 #[0x1073, 0x3055, 0x8082]
def pmpCode : Code := Code.single 0x42000000 #[0x1073, 0x3a05, 0x8082]

example : mtvecCode.fetch 0x42000000 = some ⟨.csr .rw 0 (.reg a0) 0x305, 4⟩ := by decide
example : pmpCode.fetch 0x42000000 = some ⟨.csr .rw 0 (.reg a0) 0x3A0, 4⟩ := by decide

/-- Refused at the write: `csrWrite` holds `mintthresh` only. -/
example : clearFn.check mtvecCode = false := by decide +kernel
example : clearFn.instr mtvecCode 0 = false := by decide +kernel
example : clearFn.check pmpCode = false := by decide +kernel
example : clearFn.instr pmpCode 0 = false := by decide +kernel

/-- The write rule on the encoding: `csrrw a5, mintthresh, a5` (`vPortEnterCritical`) reads and
    writes `mintthresh`, and `a5` is an unknown word; `csrwi`, `csrrsi` and `csrrci` with a nonzero
    immediate write it too. A write of any other CSR is refused, also of one in `csrRead`. -/
example : (Instr.csr .rw a5 (.reg a5) 0x347).effect = .write a5 .any := by decide
example : (Instr.csr .rw 0 (.imm 7) 0x347).effect = .write 0 .any := by decide
example : (Instr.csr .rs a0 (.imm 8) 0x347).effect = .write a0 .any := by decide
example : (Instr.csr .rc a0 (.reg a1) 0x347).effect = .write a0 .any := by decide
example : (Instr.csr .rw 0 (.reg a0) 0x305).effect = .reject := by decide
example : (Instr.csr .rw 0 (.reg a0) 0x3A0).effect = .reject := by decide
example : (Instr.csr .rw 0 (.reg a0) 0xB00).effect = .reject := by decide
example : (Instr.csr .rs a0 (.reg a1) 0x300).effect = .reject := by decide

end TypedTests.RV32Csr
