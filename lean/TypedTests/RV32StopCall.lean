import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Tail

/-
Callees that may stop (unit U20c, docs/rv32/u20-noreturn-design.md): a callee's stops are among its
caller's, and the caller's are apart from its full region (`Prog.okAS`, so `Prog.ok` and
`Prog.okA`). A callee that reaches a stop then leaves the caller's region at one of the caller's
stops, and the caller meets its signature or reaches one of its stops (`Prog.soundStop`,
`Prog.soundASStop`).

On the closed set of TypedTests/RV32Tail.lean: `flash_init_state` (`fs`) calls
`esp_flash_chip_driver_initialized` (`chip`, `jal ra`) and tail-calls `mspi_timing_flash_tuning`
(`tun`, `jal x0`). With stops in the callees' records, the caller's list must hold them: the call
(`call_sound`) and the tail call (`tail_sound`) both compose through `VerifiedImgStop.call_widen`.
Stops in a record that the function never reaches only weaken its theorem.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32StopCall
open NoCompiler.RV32 TypedTests.RV32Tail
open NoCompiler.Typed (Sig)

/-- `__assert_func` and `abort` of the ESP32-C61 fixture. -/
def assertFunc : Word := 0x40804036
def abortFn : Word := 0x40803fc0

/-! ## A closed set: the caller holds its callees' stops -/

/-- The tail callee may reach `__assert_func`, the called one `abort`; the caller's list is the
    union. -/
def fsS : Fn := { fs with stops := [abortFn, assertFunc] }
def tunS : Fn := { tun with stops := [assertFunc] }
def chipS : Fn := { chip with stops := [abortFn] }

def prog : List Fn := [fsS, tunS, chipS]

theorem chk : Prog.ok code prog = true := by decide +kernel

/-- `flash_init_state` meets its signature or reaches `abort` or `__assert_func`, on its full region:
    its callee and its tail callee each meet theirs or reach one of their stops. -/
theorem fs_meetsStop (T : TokEnv) :
    MeetsStop code fsS.fullDom fsS.entry T fsS.sig [abortFn, assertFunc] :=
  Prog.soundStop code T prog chk fsS (by simp [prog])

/-- info: 'TypedTests.RV32StopCall.fs_meetsStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fs_meetsStop

/-- The callees' results in the same set. -/
theorem tun_meetsStop (T : TokEnv) :
    MeetsStop code tunS.fullDom tunS.entry T tunS.sig [assertFunc] :=
  Prog.soundStop code T prog chk tunS (by simp [prog])

/-! ## Refused sets -/

/-- A caller whose list misses a stop of its tail callee, or of its called callee: refused. -/
example : Prog.ok code [{ fs with stops := [abortFn] }, tunS, chipS] = false := by decide +kernel
example : Prog.ok code [{ fs with stops := [assertFunc] }, tunS, chipS] = false := by decide +kernel
example : Prog.ok code [fs, tunS, chip] = false := by decide +kernel
example : Prog.ok code [fs, tun, chipS] = false := by decide +kernel

/-- A stop inside the caller's full region (here the entry of its callee `chip`) is refused, though
    the callee's list holds it. -/
example : Prog.ok code [{ fs with stops := [0x408004b6] }, tun, { chip with stops := [0x408004b6] }] =
    false := by decide +kernel

/-- Without stops in the callees the set is as before, and the caller may still list more stops. -/
example : Prog.ok code [{ fs with stops := [assertFunc] }, tun, chip] = true := by decide +kernel

/-! ## An assumed callee that may stop -/

/-- `mspi_timing_flash_tuning` assumed, with the stops its screen found: `[__assert_func]`. -/
def assumedS : List (Word × Sig × Dom × List Word) := [(0x4080312a, sigTun, domTun, [assertFunc])]

def fsA : Fn := { fs with stops := [assertFunc] }

theorem chkA : Prog.okAS code assumedS [fsA, chip] = true := by decide +kernel

/-- If the assumed callee meets its signature or reaches `__assert_func` on its own bytes, the
    caller meets its signature or reaches `__assert_func`. -/
theorem fsA_meetsStop (T : TokEnv)
    (hA : ∀ p ∈ assumedS, MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    MeetsStop code fsA.fullDom fsA.entry T fsA.sig [assertFunc] :=
  Prog.soundASStop code T assumedS hA [fsA, chip] chkA fsA (by simp)

/-- info: 'TypedTests.RV32StopCall.fsA_meetsStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fsA_meetsStop

/-- The caller must hold the assumed callee's stops. -/
example : Prog.okAS code assumedS [fs, chip] = false := by decide +kernel
example : Prog.okAS code assumedS [{ fs with stops := [abortFn] }, chip] = false := by decide +kernel

/-- An assumed callee with no stops is `Prog.okA`'s entry: the old form decides the same. -/
example : Prog.okAS code [(0x4080312a, sigTun, domTun, [])] [fs, chip] =
    Prog.okA code [(0x4080312a, sigTun, domTun)] [fs, chip] := rfl
example : Prog.okA code [(0x4080312a, sigTun, domTun)] [fs, chip] = true := by decide +kernel

end TypedTests.RV32StopCall
