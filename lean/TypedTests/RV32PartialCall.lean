import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Tail

/-
Callees that may not terminate (unit U23c, docs/rv32/u23-may-loop-design.md question 6). A callee in
a table may be `partial` only if its caller is (`Prog.okAS`, so `Prog.ok`): a `partial` caller's
theorem `MeetsP` uses only its callees' `MeetsP`, through the call and the tail call rules stated for
every prefix (`call_sound`, `tail_sound` with `Runs.prefixes`, `VerifiedImgP.callRuns`).

On the closed set of TypedTests/RV32Tail.lean: `flash_init_state` (`fs`) calls
`esp_flash_chip_driver_initialized` (`chip`, `jal ra`) and tail-calls `mspi_timing_flash_tuning`
(`tun`, `jal x0`). With both callees `partial`, the set is accepted when the caller is `partial`
too, and `Prog.soundP` gives the caller `MeetsP`. A caller that is not `partial` is refused by
`Prog.ok`, though its own `Fn.check` accepts it: the condition is on the table, not on the
instruction. An assumed callee may be `partial` too; the hypothesis is then its `MeetsP`
(`Prog.soundALP`).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32PartialCall
open NoCompiler.RV32 TypedTests.RV32Tail
open NoCompiler.Typed (Sig)

def sigFsP : Sig := { sigFs with isPartial := true }
def sigTunP : Sig := { sigTun with isPartial := true }
def sigChipP : Sig := { sigChip with isPartial := true }

def tableP : List (Word × Sig × Dom) := [(0x408004b6, sigChipP, domChip), (0x4080312a, sigTunP, domTun)]

def fsP : Fn := { fs with sig := sigFsP, callees := tableP }
def tunP : Fn := { tun with sig := sigTunP }
def chipP : Fn := { chip with sig := sigChipP }

def progP : List Fn := [fsP, tunP, chipP]

theorem chkP : Prog.ok code progP = true := by decide +kernel

/-- `flash_init_state`, `partial`, meets its signature without termination on its full region: its
    called and its tail-called callee each meet theirs without termination. -/
theorem fsP_meetsP (T : TokEnv) : MeetsP code fsP.fullDom fsP.entry T sigFsP [] :=
  Prog.soundP code T progP chkP fsP (by simp [progP])

/-- info: 'TypedTests.RV32PartialCall.fsP_meetsP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fsP_meetsP

/-! ## Refused: a `partial` callee of a caller that is not -/

/-- The caller that is not `partial`, with the `partial` callees in its table: its own check
    accepts it (the call and the tail call do not look at `isPartial`), the set does not. -/
def fsT : Fn := { fs with callees := tableP }
example : fsT.check code = true := by decide +kernel
example : Prog.ok code [fsT, tunP, chipP] = false := by decide +kernel

/-- One `partial` callee is enough to refuse it: the tail callee, or the called one. -/
example : Prog.ok code [{ fs with callees := [(0x408004b6, sigChip, domChip), (0x4080312a, sigTunP, domTun)] },
    tunP, chip] = false := by decide +kernel
example : Prog.ok code [{ fs with callees := [(0x408004b6, sigChipP, domChip), (0x4080312a, sigTun, domTun)] },
    tun, chipP] = false := by decide +kernel

/-- A `partial` caller may call callees that are not (unit U23b). -/
example : Prog.ok code [{ fs with sig := sigFsP }, tun, chip] = true := by decide +kernel

/-! ## An assumed callee that may not terminate -/

/-- `mspi_timing_flash_tuning` assumed with a `partial` signature and no stops. -/
def assumedP : List (Word × Sig × Dom × List Word) := [(0x4080312a, sigTunP, domTun, [])]

def fsA : Fn := { fs with sig := sigFsP, callees := [(0x408004b6, sigChip, domChip), (0x4080312a, sigTunP, domTun)] }

theorem chkA : Prog.okAS code assumedP [fsA, chip] = true := by decide +kernel

/-- If the assumed callee meets its signature without termination on its own bytes, the caller
    meets its own without termination. -/
theorem fsA_meetsP (T : TokEnv)
    (hA : ∀ p ∈ assumedP, if p.2.1.isPartial then MeetsP code p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    MeetsP code fsA.fullDom fsA.entry T sigFsP [] :=
  Prog.soundALP code T assumedP hA [fsA, chip] chkA fsA (by simp)

/-- info: 'TypedTests.RV32PartialCall.fsA_meetsP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fsA_meetsP

/-- The callee in the same set that is not `partial` still meets its signature under that
    hypothesis. -/
theorem chipA_meets (T : TokEnv)
    (hA : ∀ p ∈ assumedP, if p.2.1.isPartial then MeetsP code p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    Meets code chip.fullDom chip.entry T chip.sig :=
  Prog.soundAL code T assumedP hA [fsA, chip] chkA chip (by simp)

/-- A caller that is not `partial` may not use the assumed `partial` callee. -/
example : Prog.okAS code assumedP [{ fsA with sig := sigFs }, chip] = false := by decide +kernel

end TypedTests.RV32PartialCall
