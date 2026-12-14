import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
Comparison branches (unit U13, docs/rv32/u13-branch-facts.md): `bltu`/`bgeu` and `blt`/`bge` add
`a < b` on one arm and `b ≤ a` on the other, of what the words read as: unsigned in the window
`[0, 2^32)`, signed in `[-2^31, 2^31)`. A register's type is its word modulo 2^32, so a constant is
read as its representative in the window, and any other type as itself only on condition that it
lies in the window: the fact is `¬(window) ∨ a < b` (`ltFacts`, `brFacts_sound`).

On the real bytes of `pmu_lp_system_analog_param_default` (0x42003740, flash) of the ESP32-C61
fixture, an `assert(x <= 1)` that compiles to `bgeu`:

    li   a5, 1                  -- point 0
    bgeu a5, a0, +24            -- point 1, to point 13
    addi sp, sp, -16            -- point 3: the path to `__assert_func`
    li   a3, 0; li a2, 0; li a1, 0; li a0, 0
    sw   ra, 12(sp)
    auipc ra, ...; jalr ra, ...(ra)   -- points 9 and 11; __assert_func does not return
    li   a5, 12                 -- point 13
    mul  a0, a0, a5             -- point 14
    lui  a5, ...; addi a5, a5, 840; add a0, a0, a5   -- points 16, 18, 20
    ret                         -- point 21

The signature (the annotation language, written out):

    fn pmu_lp_system_analog_param_default [x]
      in     a0: int(x)
      where  0 ≤ x ∧ x ≤ 1
      stack  0

The fall-through of the `bgeu` adds `¬(0 ≤ x ∧ x < 2^32) ∨ 1 < x`, which the entry constraint
contradicts, so the path to `__assert_func` is dead (unit U11) and `Fn.check_sound` gives `Meets` on
the function's own 44 bytes, with no callee.

The refused claims (`check = false`): `where x ≤ 1` (x = -1 is the word 0xffffffff, which the
`bgeu` does not take), and `where -3 ≤ x ∧ x ≤ 1` (a signed range for an unsigned comparison).
The facts themselves, on concrete types: a constant read in each window, the wrap-around of a
`lui` constant in a signed comparison, and an unsigned range for a signed comparison.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Cmp
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def x : IExpr := .var 0

/-! ## The facts -/

/-- A constant is read as its representative in the window: `0xfffff000` is `-4096` signed. -/
example : cmpRead (-2 ^ 31) (.lit 0xfffff000) = (.lit (-4096), none) := by decide
example : cmpRead 0 (.lit 0xfffff000) = (.lit 0xfffff000, none) := by decide
example : cmpRead 0 (.lit (-1)) = (.lit 0xffffffff, none) := by decide
/-- Any other type is read as itself, on condition that it lies in the window. -/
example : cmpRead 0 x = (x, some (inWindow 0 x)) := by decide

/-- Two constants: the facts have no condition. -/
example : brFacts ⟨[(a5, .lit 1), (a0, .lit (-1))], [], .search, [], false, none⟩ .bgeu a5 a0 =
    ([.le (.lit 0xffffffff) (.lit 1)], [.lt (.lit 1) (.lit 0xffffffff)]) := by decide
/-- A constant and a variable: the variable's window is the condition. -/
example : brFacts ⟨[(a5, .lit 1), (a0, x)], [], .search, [], false, none⟩ .bgeu a5 a0 =
    ([.or (.not (inWindow 0 x)) (.le x (.lit 1))], [.or (.not (inWindow 0 x)) (.lt (.lit 1) x)]) := by
  decide
/-- An untyped register (any word): no fact. -/
example : brFacts ⟨[(a0, x)], [], .search, [], false, none⟩ .bltu a5 a0 = ([], []) := by decide

/-! ## pmu_lp_system_analog_param_default -/

def code : Code :=
  ⟨[⟨0x42003740, #[0x4785, 0xfc63, 0x00a7, 0x1141, 0x4681, 0x4601, 0x4581, 0x4501, 0xc606, 0x1097,
    0xfe80, 0x80e7, 0x8e40, 0x47b1, 0x0533, 0x02f5, 0x27b7, 0x4201, 0x8793, 0x3487, 0x953e,
    0x8082]⟩]⟩

example : code.fetch 0x42003742 = some ⟨.branch .bgeu a5 a0 24, 4⟩ := by decide
example : code.fetch 0x4200376a = some ⟨.jalr 0 1 0, 2⟩ := by decide

def sigWith (pre : Constr) : Sig := { params := [0], inRegs := [(a0, x)], pre := pre }

/-- `0 ≤ x ∧ x ≤ 1`. -/
def inRange : Constr := .and (.le (.lit 0) x) (.le x (.lit 1))

def T0 : Ty := ⟨[(a0, x)] ++ keptTy, [], .search, [], false, none⟩
/-- After `li a5, 1`. -/
def T1 : Ty := T0.setReg a5 (.lit 1)
/-- From the `mul` on: a0 is any word. -/
def Tk : Ty := ⟨keptTy, [], .search, [], false, none⟩
def bot : Ty := ⟨[], [.ff], .search, [], false, none⟩

def types : List (Nat × Ty) :=
  [(0, T0), (1, T1), (3, bot), (4, bot), (5, bot), (6, bot), (7, bot), (8, bot), (9, bot),
    (11, bot), (13, T0), (14, Tk), (16, Tk), (18, Tk), (20, Tk), (21, Tk)]

def fnWith (pre : Constr) : Fn :=
  { sig := sigWith pre, entry := 0x42003740, size := 22, regVar := keptVars, types := types,
    fresh := 30 }

def pmu : Fn := fnWith inRange

/-- The fall-through of the `bgeu`. -/
def fall : Ty := T1.addFacts (brFacts T1 .bgeu a5 a0).2

example : pmu.dead fall = true := by decide +kernel
/-- `x ≤ 1` allows x = -1 (the word 0xffffffff, above 1): not dead. -/
example : (fnWith (.le x (.lit 1))).dead fall = false := by decide +kernel
/-- A signed range for an unsigned comparison: not dead. -/
example : (fnWith (.and (.le (.lit (-3)) x) (.le x (.lit 1)))).dead fall = false := by decide +kernel
/-- The taken arm is live. -/
example : pmu.dead (T1.addFacts (brFacts T1 .bgeu a5 a0).1) = false := by decide +kernel

theorem pmu_check : pmu.check code = true := by decide +kernel

/-- `pmu_lp_system_analog_param_default` meets its signature on its own 44 bytes: it returns, and it
    never calls `__assert_func` when `0 ≤ x ≤ 1`. -/
theorem pmu_meets (T : TokEnv) : Meets code [(0x42003740, 44)] 0x42003740 T (sigWith inRange) :=
  pmu.check_sound code T pmu_check rfl

/-- info: 'TypedTests.RV32Cmp.pmu_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pmu_meets

/-- Refused: `x ≤ 1`, and `-3 ≤ x ≤ 1`. The edge into the dead path is not accepted. -/
example : (fnWith (.le x (.lit 1))).check code = false := by decide +kernel
example : (fnWith (.le x (.lit 1))).instr code 1 = false := by decide +kernel
example : (fnWith (.and (.le (.lit (-3)) x) (.le x (.lit 1)))).check code = false := by decide +kernel

/-! ## Signed comparisons -/

/-- `0 ≤ p ∧ p ≤ 5`. -/
def small : Constr := .and (.le (.lit 0) x) (.le x (.lit 5))

def fnPre (pre : Constr) : Fn := { pmu with sig := sigWith pre }

/-- `lui a5, 0xfffff; blt a0, a5`: a5 is -4096 signed. For `0 ≤ p ≤ 5` the taken arm (`p < -4096`)
    is dead and the fall-through live; read as the unsigned `0xfffff000` it would be the other way
    round. -/
def W : Ty := ⟨[(a0, x), (a5, .lit 0xfffff000)], [], .search, [], false, none⟩
example : (fnPre small).dead (W.addFacts (brFacts W .blt a0 a5).1) = true := by decide +kernel
example : (fnPre small).dead (W.addFacts (brFacts W .blt a0 a5).2) = false := by decide +kernel

/-- `li a5, -1; blt a5, a0`: the fall-through (`p ≤ -1`) is dead for `0 ≤ p < 2^31`, and not for the
    unsigned range `0 ≤ p < 2^32` (p = 2^31 reads as -2^31). -/
def M : Ty := ⟨[(a0, x), (a5, .lit (-1))], [], .search, [], false, none⟩
example : (fnPre (inWindow (-2 ^ 31) x |>.and (.le (.lit 0) x))).dead
    (M.addFacts (brFacts M .blt a5 a0).2) = true := by decide +kernel
example : (fnPre (inWindow 0 x)).dead (M.addFacts (brFacts M .blt a5 a0).2) = false := by
  decide +kernel

end TypedTests.RV32Cmp
