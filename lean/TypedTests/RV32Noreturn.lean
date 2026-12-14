import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
Dead points (unit U11, docs/rv32/u11-noreturn.md): a type whose facts contradict each other
(`Fn.dead`: the negation of one of them follows) is never reached, so an edge from it is accepted
whatever its target (`Fn.edgeOk`) and the instruction at a point with it is accepted whatever it is
(`Fn.instr`). On the real bytes of `check_lock_nonzero` (0x408015c0, IRAM) of the ESP32-C61 fixture:

    bne  a0, zero, +16      -- 0x408015c0, point 0
    addi sp, sp, -16        -- point 1: the path to `__assert_func`
    li   a3, 0; li a2, 0; li a1, 0
    sw   ra, 12(sp)
    jal  ra, __assert_func  -- point 6, 4 bytes; __assert_func does not return
    ret                     -- point 8

The signature (the annotation language, written out):

    fn check_lock_nonzero [p]
      in     a0: int(p)
      where  0 < p ∧ p < 2^32
      stack  0

The fall-through of the `bne` adds `2^32 ∣ p − 0`, which the entry constraint contradicts, so the
path to `__assert_func` is dead: the record gives its points the type `{facts := [ff]}`, the
function calls nothing (`callees = []`), and `Fn.check_sound` gives `Meets` on its own 18 bytes.
`__assert_func` is not in the table and nothing is assumed of it.

The refused claims (`check = false`): the same record under `where p ≠ 0` (an `int(p)` is a word
modulo 2^32, and `p = 2^32` satisfies `p ≠ 0 ∧ 2^32 ∣ p`, so the path is not dead), under no entry
constraint, and a record that calls the live return point dead.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Noreturn
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def p : IExpr := .var 0

def code : Code :=
  ⟨[⟨0x408015c0, #[0xe901, 0x1141, 0x4681, 0x4601, 0x4581, 0xc606, 0x20ef, 0x26b0, 0x8082]⟩]⟩

example : code.fetch 0x408015c0 = some ⟨.branch .bne a0 0 16, 2⟩ := by decide
example : code.fetch 0x408015cc = some ⟨.jal Reg.ra 0x2a6a, 4⟩ := by decide
example : code.fetch 0x408015d0 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- `0 < p ∧ p < 2^32`: `a0` is not 0. -/
def nonzero : Constr := .and (.lt (.lit 0) p) (.lt p (.lit (2 ^ 32)))

def sigWith (pre : Constr) : Sig := { params := [0], inRegs := [(a0, p)], pre := pre }

def T0 : Ty := ⟨[(a0, p)] ++ keptTy, [], .search, [], false, none⟩

/-- The type of a dead point. -/
def bot : Ty := ⟨[], [.ff], .search, [], false, none⟩

/-- The record: the entry type at the branch and at the return (the taken edge adds a fact that
    the return does not need), the dead type on the path to `__assert_func`. -/
def types (ret : Ty := T0) : List (Nat × Ty) :=
  [(0, T0), (1, bot), (2, bot), (3, bot), (4, bot), (5, bot), (6, bot), (8, ret)]

def fnWith (pre : Constr) (ret : Ty := T0) : Fn :=
  { sig := sigWith pre, entry := 0x408015c0, size := 9, regVar := keptVars, types := types ret,
    fresh := 30 }

def cln : Fn := fnWith nonzero

/-- The fall-through of the `bne`: `2^32 ∣ p − 0`. Under `0 < p < 2^32` it is dead. -/
def fall : Ty := T0.addFacts [eqMod32 p (.lit 0)]

example : cln.dead fall = true := by decide +kernel
example : (fnWith (.not (.eq p (.lit 0)))).dead fall = false := by decide +kernel
example : cln.dead bot = true := by decide +kernel
example : cln.dead T0 = false := by decide +kernel

theorem cln_check : cln.check code = true := by decide +kernel

/-- `check_lock_nonzero` meets its signature on its own 18 bytes: it returns, and it never calls
    `__assert_func` when `a0 ≠ 0`. -/
theorem cln_meets (T : TokEnv) : Meets code [(0x408015c0, 18)] 0x408015c0 T (sigWith nonzero) :=
  cln.check_sound code T cln_check rfl

/-- info: 'TypedTests.RV32Noreturn.cln_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cln_meets

/-! ## Refused claims -/

/-- `p ≠ 0` without the bound: `p = 2^32` is a model, the fall-through is not dead, and the edge
    into the dead type is refused. -/
example : (fnWith (.not (.eq p (.lit 0)))).check code = false := by decide +kernel
example : (fnWith (.not (.eq p (.lit 0)))).instr code 0 = false := by decide +kernel

/-- No entry constraint: the same. -/
example : (fnWith .tt).check code = false := by decide +kernel

/-- The return point is live (the taken edge is satisfiable): calling it dead is refused. -/
example : (fnWith nonzero bot).check code = false := by decide +kernel
example : (fnWith nonzero bot).instr code 0 = false := by decide +kernel

end TypedTests.RV32Noreturn
