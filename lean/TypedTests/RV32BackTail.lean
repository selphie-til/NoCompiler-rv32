import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
Backward edges into a shared tail (unit U16, docs/rv32/u16-back-tail.md). `-Os` lays a return
sequence out before code that jumps back to it; the edge is no loop's, since the tail cannot reach
the jump. The record lists the tails (`Fn.tails`, sets of points that no edge leaves), and a
backward edge into a tail that does not hold its source needs no loop (`Fn.edgeOk0`); the rank puts
where a point is with respect to each tail first (`Fn.tailRk`), so `Fn.check_sound` still gives
`Meets`, termination included.

The accepted function, ten bytes of RV32C at 0x40800000 (the shape of `charge_pump_enable`'s tail):

    c.bnez a0, +6     -- point 0
    c.li   a0, 1      -- point 1
    ret               -- point 2: the tail {2}
    c.li   a0, 2      -- point 3
    c.j    -4         -- point 4: back to point 2

    fn back_tail [p]
      in  a0: int(p)
      out a0: int
      stack 0

The refused records (`check = false`): the same function with no tails (the backward edge is then a
loop's, and point 2 is no loop head); a real loop (`c.addi a0, 1; c.j -2`, which never returns)
under every way of calling its points a tail: a tail the loop leaves is not closed, and a tail that
holds both ends of the backward edge is not entered by it.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32BackTail
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def p : IExpr := .var 0

def code : Code := Code.single 0x40800000 #[0xe119, 0x4505, 0x8082, 0x4509, 0xbff5]

example : code.fetch 0x40800000 = some ⟨.branch .bne a0 0 6, 2⟩ := by decide
example : code.fetch 0x40800004 = some ⟨.jalr 0 1 0, 2⟩ := by decide
example : code.fetch 0x40800008 = some ⟨.jal 0 (-4), 2⟩ := by decide

def btSig : Sig := { params := [0], inRegs := [(a0, p)], outVars := [20], outRegs := [(a0, .var 20)] }

def T0 : Ty := ⟨[(a0, p)] ++ keptTy, [], .search, [], false, none⟩

/-- The tail's type: `a0` is any value `y` (30); both edges into it bind `y`. -/
def J : Ty := ⟨[(a0, .var 30)] ++ keptTy, [], .search, [], false, none⟩

def types : List (Nat × Ty) :=
  [(0, T0), (1, T0), (2, J), (3, T0), (4, ⟨[(a0, .lit 2)] ++ keptTy, [], .search, [], false, none⟩)]

def fnWith (tails : List (List Nat)) : Fn :=
  { sig := btSig, entry := 0x40800000, size := 5, regVar := keptVars, types := types, fresh := 31,
    tails := tails }

def bt : Fn := fnWith [[2]]

theorem bt_check : bt.check code = true := by decide +kernel

/-- The function meets its signature on its own 10 bytes: it returns, after taking the backward
    edge at most once. -/
theorem bt_meets (T : TokEnv) : Meets code [(0x40800000, 10)] 0x40800000 T btSig :=
  bt.check_sound code T bt_check rfl

/-- info: 'TypedTests.RV32BackTail.bt_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bt_meets

/-- Without the tail, the backward edge at point 4 needs a loop head at point 2. -/
example : (fnWith []).check code = false := by decide +kernel
example : (fnWith []).instr code 4 = false := by decide +kernel

/-- A tail that point 4 is in too: the edge does not enter it, and needs a loop. -/
example : (fnWith [[2, 3, 4]]).instr code 4 = false := by decide +kernel

/-! ## A real loop is no tail -/

/-- `c.addi a0, 1; c.j -2`: a loop with no exit. -/
def loopCode : Code := Code.single 0x40800000 #[0x0505, 0xbffd]

example : loopCode.fetch 0x40800002 = some ⟨.jal 0 (-2), 2⟩ := by decide

def loopWith (tails : List (List Nat)) : Fn :=
  { sig := btSig, entry := 0x40800000, size := 2, regVar := keptVars,
    types := [(0, ⟨keptTy, [], .search, [], false, none⟩), (1, ⟨keptTy, [], .search, [], false, none⟩)], fresh := 31,
    tails := tails }

/-- No tails: the backward edge needs a loop head. -/
example : (loopWith []).check loopCode = false := by decide +kernel
/-- The head alone as a tail: the edge into it would enter it, but the edge out of it leaves it. -/
example : (loopWith [[0]]).check loopCode = false := by decide +kernel
example : (loopWith [[0]]).instr loopCode 0 = false := by decide +kernel
/-- The whole loop as a tail: closed, but the backward edge does not enter it. -/
example : (loopWith [[0, 1]]).check loopCode = false := by decide +kernel
/-- Each point its own tail: the edge out of the head leaves its tail. -/
example : (loopWith [[0], [1]]).check loopCode = false := by decide +kernel

end TypedTests.RV32BackTail
