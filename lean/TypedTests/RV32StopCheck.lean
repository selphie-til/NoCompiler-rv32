import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Tail

/-
Stops in the checker (unit U20b, docs/rv32/u20-noreturn-design.md): a call or jump to an address of
`Fn.stops` at a live point ends the path (`Fn.stopOk`), and the function meets its signature or
reaches one of its stops (`Fn.check_sound_stop`, `MeetsStop`). On the real bytes of
`check_lock_nonzero` (0x408015c0, IRAM) of the ESP32-C61 fixture:

    c.bnez a0, .+16         -- point 0: to the return
    addi   sp, sp, -16      -- point 1
    li     a3, 0            -- point 2
    li     a2, 0            -- point 3
    li     a1, 0            -- point 4
    sw     ra, 12(sp)       -- point 5
    jal    ra, __assert_func  -- point 6, 4 bytes: 0x40804036
    ret                     -- point 8

With `in a0: int(p)` and no entry constraint, a0 may be 0 and the call is made: with `__assert_func`
in the stops the function is accepted and meets its signature or reaches `__assert_func`
(`lock_meetsStop`). Without the stop, or with another one (`abort`), the call is refused; a stop
inside the function's full region is refused too. With `where 0 < p ∧ p < 2^32` the path to the call
is dead (unit U11), the record has no stops, and the function states `Meets` as before
(`dead_meets`). A callee's stops must be among its caller's (`Prog.ok`; callees that may stop are
unit U20c, TypedTests/RV32StopCall.lean).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32StopCheck
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def entry : Word := 0x408015c0

/-- `__assert_func` and `abort` of the fixture. -/
def assertFunc : Word := 0x40804036
def abortFn : Word := 0x40803fc0

def code : Code :=
  Code.single entry #[0xe901, 0x1141, 0x4681, 0x4601, 0x4581, 0xc606, 0x20ef, 0x26b0, 0x8082]

/-- The call at point 6. -/
def call : Instr := .jal Reg.ra 0x2a6a

example : code.fetch 0x408015cc = some ⟨call, 4⟩ := by decide

/-- `in a0: int(p)`, `stack 16`; `p` is variable 0. -/
def sigLock : Sig := { params := [0], inRegs := [(a0, .var 0)], stack := 16 }

/-- `sp₀ + d`: the entry sp is variable 3 (`keptVars`). -/
def sp0 (d : Int) : IExpr := (IExpr.var 3).add (.lit d)

def T0 : Ty := ⟨(a0, .var 0) :: keptTy, [], .search, [], false, none⟩
def T1 : Ty := T0.setReg Reg.sp (sp0 (-16))

def lockFn : Fn :=
  { sig := sigLock, entry := entry, size := 9, regVar := keptVars,
    types := [(0, T0), (1, T0), (2, T1), (3, T1), (4, T1), (5, T1), (6, T1), (8, T0)], fresh := 30,
    stops := [assertFunc] }

theorem chk : lockFn.check code = true := by decide +kernel

/-- `check_lock_nonzero` meets its signature or reaches `__assert_func`. -/
theorem lock_meetsStop (T : TokEnv) :
    MeetsStop code [(lockFn.entry, 2 * lockFn.size)] lockFn.entry T lockFn.sig [assertFunc] :=
  lockFn.check_sound_stop code T chk rfl

/-- info: 'TypedTests.RV32StopCheck.lock_meetsStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lock_meetsStop

example : lockFn.stopOk 6 T1 call = true := by decide +kernel

/-- Without the stop, or with another one, the call goes to no function of the table and to no stop:
    refused. -/
example : { lockFn with stops := [] }.instr code 6 = false := by decide +kernel
example : { lockFn with stops := [abortFn] }.instr code 6 = false := by decide +kernel
example : { lockFn with stops := [abortFn] }.check code = false := by decide +kernel

/-- A stop inside the function's full region (here a callee's region) is not one. -/
example : { lockFn with callees := [(assertFunc, { params := [], inRegs := [] }, [(assertFunc, 56)])] }.stopOk
    6 T1 call = false := by decide +kernel

/-- A jump without link to a stop ends the path too; a jump with another link register does not. -/
example : lockFn.stopOk 6 T1 (.jal 0 0x2a6a) = true := by decide +kernel
example : lockFn.stopOk 6 T1 (.jal 5 0x2a6a) = false := by decide +kernel

/-- `jalr` through a register whose value is the stop (as after `auipc ra`), or is not known. -/
example : lockFn.stopOk 6 (T1.setReg Reg.ra (.lit 0x40804036)) (.jalr Reg.ra Reg.ra 0) = true := by
  decide +kernel
example : lockFn.stopOk 6 T1 (.jalr Reg.ra Reg.ra 0) = false := by decide +kernel

/-- The stack before the stop is checked as before: without `stack 16` the frame is refused. -/
example : { lockFn with sig := { sigLock with stack := 0 } }.check code = false := by decide +kernel

/-! ## A dead path: no stops, `Meets` -/

/-- `where 0 < p ∧ p < 2^32`: a0 is not 0, so the path to the call is dead (U11). -/
def sigNz : Sig :=
  { sigLock with pre := .and (.lt (.lit 0) (.var 0)) (.lt (.var 0) (.lit (2 ^ 32))) }

def deadTy : Ty := ⟨[], [.ff], .search, [], false, none⟩

def deadFn : Fn :=
  { sig := sigNz, entry := entry, size := 9, regVar := keptVars,
    types := [(0, T0), (1, deadTy), (2, deadTy), (3, deadTy), (4, deadTy), (5, deadTy), (6, deadTy),
      (8, T0)], fresh := 30 }

theorem chk_dead : deadFn.check code = true := by decide +kernel

/-- With no stops the function states `Meets`, by `Fn.check_sound` as before. -/
theorem dead_meets (T : TokEnv) : Meets code [(deadFn.entry, 2 * deadFn.size)] deadFn.entry T deadFn.sig :=
  deadFn.check_sound code T chk_dead rfl

/-- info: 'TypedTests.RV32StopCheck.dead_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dead_meets

/-! ## A closed set: a callee's stops are its caller's -/

open TypedTests.RV32Tail in
/-- `mspi_timing_flash_tuning`, the tail callee of `flash_init_state`, with a stop in its record: the
    set is refused, since the caller's list does not hold the callee's stop (unit U20c). -/
example : Prog.ok TypedTests.RV32Tail.code [fs, { tun with stops := [assertFunc] }, chip] = false := by
  decide +kernel

/-- A function with stops may be in a set when nothing calls it, and the set states `MeetsStop` for
    it and `Meets` for the others. -/
def prog : List Fn := [lockFn]

theorem chk_prog : Prog.ok code prog = true := by decide +kernel

theorem prog_meetsStop (T : TokEnv) : MeetsStop code lockFn.fullDom lockFn.entry T lockFn.sig [assertFunc] :=
  Prog.soundStop code T prog chk_prog lockFn (by simp [prog])

end TypedTests.RV32StopCheck
