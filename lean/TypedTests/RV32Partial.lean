import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Check
import TypedTests.RV32Sum

/-
Functions that may not terminate (unit U23b, docs/rv32/u23-may-loop-design.md). A function whose
signature is `partial` needs no measure on a backward edge to a loop head (`Fn.edgeOk0`); the loop
structure is required as before. Its theorem is `MeetsP` (`Fn.check_soundP`, `Prog.soundP`): every
prefix of every run is safe, and a run that returns does so as the signature says. It does not say
that the function returns.

The waiting loop, four bytes of RV32C at 0x40800000:

    L: c.beqz a0, L     -- point 0: the loop head, waits while a0 = 0
       ret              -- point 1

    partial fn wait [p]
      in a0: int(p)
      stack 0
    inv at L [] a0: int(p)          -- no `decreases`: the record's measure is the placeholder 0

The same record without `partial` is refused: the placeholder measure 0 does not decrease. So are
`nc_sum`'s loop (TypedTests/RV32Sum.lean) checked as `partial` with a backward edge that is no loop
head's or comes from outside the loop's interval, and a `partial` loop that stores where its
signature gives no capability. `nc_sum` itself, checked as `partial` with the placeholder measure,
meets its signature without termination, alone (`Fn.check_soundP`) and as a closed set
(`Prog.soundP`).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Partial
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def p : IExpr := .var 0

def waitCode : Code := Code.single 0x40800000 #[0xc101, 0x8082]

example : waitCode.fetch 0x40800000 = some ⟨.branch .beq a0 0 0, 2⟩ := by decide
example : waitCode.fetch 0x40800002 = some ⟨.jalr 0 1 0, 2⟩ := by decide

def waitSig : Sig := { params := [0], inRegs := [(a0, p)], isPartial := true }

def T0 : Ty := ⟨[(a0, p)] ++ keptTy, [], .search, [], false, none⟩

def waitFn : Fn :=
  { sig := waitSig, entry := 0x40800000, size := 2, regVar := keptVars,
    types := [(0, T0), (1, T0)], fresh := 30,
    loops := [{ head := 0, last := 0, vars := [], meas := .lit 0 }] }

theorem wait_check : waitFn.check waitCode = true := by decide +kernel

/-- The waiting loop meets its signature without termination: every prefix of every run stays in its
    four bytes and touches no memory, and a run that returns does so to `ra` with the kept
    registers as on entry. It may wait for ever (when `a0 = 0`). -/
theorem wait_meetsP (T : TokEnv) : MeetsP waitCode [(0x40800000, 4)] 0x40800000 T waitSig [] :=
  waitFn.check_soundP waitCode T wait_check rfl

/-- info: 'TypedTests.RV32Partial.wait_meetsP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wait_meetsP

/-- Without `partial`, the backward edge must lower the measure, and the placeholder 0 does not. -/
def waitTotal : Fn := { waitFn with sig := { waitSig with isPartial := false } }
example : waitTotal.check waitCode = false := by decide +kernel
example : waitTotal.structOk = true := by decide +kernel
example : waitTotal.instr waitCode 0 = false := by decide +kernel

/-- A `partial` function still needs the loop: no loop head at point 0. -/
example : ({ waitFn with loops := [] } : Fn).check waitCode = false := by decide +kernel
example : ({ waitFn with loops := [] } : Fn).instr waitCode 0 = false := by decide +kernel

/-! ## A loop that stores without a capability -/

/-- `L: c.sw a1, 0(a0); c.j L`. -/
def storeCode : Code := Code.single 0x40800000 #[0xc10c, 0xbffd]

example : storeCode.fetch 0x40800000 = some ⟨.store .sw a0 a1 0, 2⟩ := by decide
example : storeCode.fetch 0x40800002 = some ⟨.jal 0 (-2), 2⟩ := by decide

/-- `partial fn spin [p] in a0: int(p)`: the store at point 0 has no capability. -/
def storeFn : Fn :=
  { waitFn with types := [(0, T0), (1, T0)], loops := [{ head := 0, last := 1, vars := [], meas := .lit 0 }] }
example : storeFn.check storeCode = false := by decide +kernel
example : storeFn.instr storeCode 0 = false := by decide +kernel
example : storeFn.instr storeCode 1 = true := by decide +kernel

/-! ## `nc_sum` checked as `partial` -/

open TypedTests.RV32Sum (sum sumCode sumSig)

/-- `nc_sum` with `partial` and the placeholder measure 0 (as the Rust checker writes for an `inv`
    without `decreases`). -/
def sumP : Fn :=
  { sum with sig := { sumSig with isPartial := true },
             loops := [{ head := 2, last := 12, vars := [21], meas := .lit 0 }] }

theorem sumP_check : sumP.check sumCode = true := by decide +kernel

theorem sumP_meetsP (T : TokEnv) :
    MeetsP sumCode [(0x42006254, 26)] 0x42006254 T { sumSig with isPartial := true } [] :=
  sumP.check_soundP sumCode T sumP_check rfl

theorem sumP_prog : Prog.ok sumCode [sumP] = true := by decide +kernel

/-- As a closed set of one, on its full region. -/
theorem sumP_set (T : TokEnv) : MeetsP sumCode sumP.fullDom sumP.entry T sumP.sig sumP.stops :=
  Prog.soundP sumCode T [sumP] sumP_prog sumP (by simp)

/-- info: 'TypedTests.RV32Partial.sumP_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumP_set

/-- The loop's interval stops short of the backward edge at point 12: the edge comes from outside it. -/
def sumShort : Fn := { sumP with loops := [{ head := 2, last := 11, vars := [21], meas := .lit 0 }] }
example : sumShort.check sumCode = false := by decide +kernel
example : sumShort.instr sumCode 12 = false := by decide +kernel

/-- No loop: the backward edge goes to a point that is no loop head. -/
def sumNoLoop : Fn := { sumP with loops := [] }
example : sumNoLoop.check sumCode = false := by decide +kernel
example : sumNoLoop.instr sumCode 12 = false := by decide +kernel

/-! Two adjacent entries tail-jump to one another. Each entry checks the same code region. -/

def mutualCode : Code := Code.single 0x40800000 #[0x006f, 0x0040, 0xf06f, 0xffdf]

def mutualFirst : Fn :=
  { waitFn with
    size := 4
    types := [(0, T0), (2, T0)]
    loops := [{ head := 0, last := 2, vars := [], meas := .lit 0 }] }

def mutualSecond : Fn := { mutualFirst with entry := 0x40800004, start := 2 }

theorem mutual_closed : Prog.ok mutualCode [mutualFirst, mutualSecond] = true := by decide +kernel

example (T : TokEnv) : MeetsP mutualCode [(0x40800000, 8)] 0x40800000 T waitSig [] :=
  Prog.soundP mutualCode T [mutualFirst, mutualSecond] mutual_closed mutualFirst (by simp)

example (T : TokEnv) : MeetsP mutualCode [(0x40800000, 8)] 0x40800004 T waitSig [] :=
  Prog.soundP mutualCode T [mutualFirst, mutualSecond] mutual_closed mutualSecond (by simp)

example : ({ mutualSecond with entry := 0x40800002, start := 1 } : Fn).check mutualCode =
    false := by decide +kernel

example : ({ mutualSecond with sig := { waitSig with isPartial := false } } : Fn).structOk =
    false := by decide +kernel

/-- The first entry can lower sp, but the jump to the second entry must satisfy its recorded sp. -/
def mutualStackCode : Code := Code.single 0x40800000 #[0x1141, 0xa009, 0xf06f, 0xffdf]

def mutualStackFn : Fn :=
  { mutualSecond with
    sig := { waitSig with stack := 16 }
    types := [(0, T0), (1, T0.setReg Reg.sp ((.var 3 : IExpr).add (.lit (-16)))), (2, T0)] }

example : mutualStackFn.instr mutualStackCode 0 = true := by decide +kernel
example : mutualStackFn.instr mutualStackCode 1 = false := by decide +kernel
example : mutualStackFn.check mutualStackCode = false := by decide +kernel

end TypedTests.RV32Partial
