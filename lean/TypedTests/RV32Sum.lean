import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
The RV32 checker (NoCompiler/RV32/Check.lean) on `nc_sum`, cut from the ESP32-C61 fixture
(tests/rv32/fixtures/esp32c61.elf, 0x42006254, 26 bytes): a loop that sums `n` 32-bit words.

    nc_sum(const int *p, int n):  a5 := 0; a4 := 0;
    L: if a5 != a1 goto body; a0 := a4; ret;
    body: a3 := (a5 << 2) + a0; a3 := *(int32 *) a3; a5 += 1; a4 += a3; goto L

The signature (`nocompiler`'s annotation language, written out):

    fn nc_sum [p, n]
      in     a0: int(p), a1: int(n)
      borrow p ↦ bytes[4n] ro
      where  4 ∣ p
      out    a0: int
      stack  0
    inv at L [i] a5: int(i), a4: int(s) where 0 ≤ i ≤ n decreases n − i

The ranges of the capability (`0 ≤ p`, `0 ≤ 4n`, `p + 4n ≤ 2^32`) are global facts of the checker
(`Fn.globFacts`); they give `n ≤ 2^30`, which turns the loop's `bne` (a test modulo 2^32) into
an order: on the edge to the body, `i ≠ n (mod 2^32)` with `0 ≤ i ≤ n ≤ 2^30` gives `i < n`.

The exit of the loop (the return at parcel 5, `L + 2`) lies inside the loop's interval [2, 12]. That
costs the rank nothing: a return is not an edge, and the edge to it (2 → 4) is a forward edge
inside the interval, which keeps the measure.

The parcels are the output of `nocompiler safe disasm FILE --function nc_sum --lean`.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Sum
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Loop)

def a3 : Reg := 13
def a4 : Reg := 14

/-- Parameters `p = 0`, `n = 1`; the kept registers' variables 2 to 17 (`keptVars`); the loop's `i` is
    21 and the sum so far `s` is 22; the checker's fresh variables start at 30. -/
def p : IExpr := .var 0
def n : IExpr := .var 1
def i : IExpr := .var 21
def s : IExpr := .var 22

/-- `base ↦ bytes[len]` with the mode, borrowed. -/
def borrowOf (base len : IExpr) (mode : Mode) : Borrow :=
  { cap := { kind := .bytes { base := base, len := len, mode := mode } }, outFields := [] }

def sumSig : Sig :=
  { params := [0, 1], inRegs := [(a0, p), (a1, n)], borrow := [borrowOf p (n.smul 4) .ro],
    pre := .dvd 4 p, outVars := [20], outRegs := [(a0, .var 20)] }

def sumCode : Code :=
  { base := 0x42006254, halves := #[
    0x4781, 0x4701, 0x9463, 0x00b7, 0x853a, 0x8082, 0x9693, 0x0027,
    0x96aa, 0x4294, 0x0785, 0x9736, 0xb7f5] }

example : sumCode.fetch 0x42006254 = some ⟨.iop .addi a5 0 0, 2⟩ := by decide
example : sumCode.fetch 0x42006256 = some ⟨.iop .addi a4 0 0, 2⟩ := by decide
example : sumCode.fetch 0x42006258 = some ⟨.branch .bne a5 a1 8, 4⟩ := by decide
example : sumCode.fetch 0x4200625c = some ⟨.rop .add a0 0 a4, 2⟩ := by decide
example : sumCode.fetch 0x4200625e = some ⟨.jalr 0 1 0, 2⟩ := by decide
example : sumCode.fetch 0x42006260 = some ⟨.shift .slli a3 a5 2, 4⟩ := by decide
example : sumCode.fetch 0x42006264 = some ⟨.rop .add a3 a3 a0, 2⟩ := by decide
example : sumCode.fetch 0x42006266 = some ⟨.load .lw a3 a3 0, 2⟩ := by decide
example : sumCode.fetch 0x42006268 = some ⟨.iop .addi a5 a5 1, 2⟩ := by decide
example : sumCode.fetch 0x4200626a = some ⟨.rop .add a4 a4 a3, 2⟩ := by decide
example : sumCode.fetch 0x4200626c = some ⟨.jal 0 (-20), 2⟩ := by decide

/-- The type at the entry. -/
def T0 : Ty := ⟨[(a0, p), (a1, n)] ++ keptTy, [], .search, []⟩

/-- The loop head: `a5 = i`, `a4 = s`, `0 ≤ i ≤ n`. -/
def hd : Ty := ⟨[(a0, p), (a1, n), (a5, i), (a4, s)] ++ keptTy, [.le (.lit 0) i, .le i n], .search, []⟩

/-- The record. After the `bne`: at the exit (parcel 4) nothing is recorded beyond the registers; at the
    body (parcel 6) `i < n`. After the `lw`, a3 is the fresh 30. -/
def sumTypes : List (Nat × Ty) :=
  let S4 : Ty := ⟨hd.regs, [], .search, []⟩
  let S6 : Ty := ⟨hd.regs, hd.facts ++ [.lt i n], .search, []⟩
  let S8 := S6.setReg a3 ⟨0, [(4, 21)]⟩
  let S9 := S8.setReg a3 ⟨0, [(4, 21), (1, 0)]⟩
  let S10 := S9.setAny a3 30
  let S11 := S10.setReg a5 ⟨1, [(1, 21)]⟩
  let S12 := S11.setReg a4 ⟨0, [(1, 22), (1, 30)]⟩
  [(0, T0), (1, T0.setReg a5 (.lit 0)), (2, hd), (4, S4), (5, S4.setReg a0 s), (6, S6), (8, S8),
   (9, S9), (10, S10), (11, S11), (12, S12)]

def sum : Fn :=
  { sig := sumSig, entry := 0x42006254, size := 13, regVar := keptVars, types := sumTypes, fresh := 30,
    loops := [{ head := 2, last := 12, vars := [21], meas := n.sub i }] }

theorem sum_check : sum.check sumCode = true := by decide +kernel

/-- `nc_sum` meets its signature: from every entry state with `p` 4-aligned and `p ↦ bytes[4n]`
    borrowed read-only, it stays inside its 26 bytes and the 4n bytes it borrows, never gets stuck,
    terminates, and returns to `ra` with the callee-saved registers as on entry. -/
theorem sum_meets (T : TokEnv) : Meets sumCode [(0x42006254, 26)] 0x42006254 T sumSig :=
  sum.check_sound sumCode T sum_check

/-- info: 'TypedTests.RV32Sum.sum_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_meets

/-- Every instruction of the record is accepted, and so are the structure and the entry edge. -/
example : (List.range 13).all (sum.instr sumCode) = true := by decide +kernel
example : sum.structOk = true := by decide +kernel
example : sum.pointsOk sumCode = true := by decide +kernel
example : sum.edge none sum.initTy 0 = true := by decide +kernel

/-! ### Negative variants

Each one is refused (`check = false`), and the instruction or the structural condition that refuses it is
named by an `instr` example. -/

/-- The buffer is 4 bytes short, `bytes[4n − 4]`: the last load leaves the capability. -/
def shortSig : Sig :=
  { sumSig with borrow := [borrowOf p ((n.smul 4).add (.lit (-4))) .ro] }
def shortFn : Fn := { sum with sig := shortSig }
theorem sum_short : shortFn.check sumCode = false := by decide +kernel
example : shortFn.structOk = true := by decide +kernel
example : shortFn.instr sumCode 9 = false := by decide +kernel
example : (List.range 9).all (shortFn.instr sumCode) = true := by decide +kernel

/-- `p` is not known to be 4-aligned: the load may be misaligned, where the machine gets stuck. -/
def unalignedFn : Fn := { sum with sig := { sumSig with pre := .tt } }
theorem sum_unaligned : unalignedFn.check sumCode = false := by decide +kernel
example : unalignedFn.structOk = true := by decide +kernel
example : unalignedFn.instr sumCode 9 = false := by decide +kernel
example : (List.range 9).all (unalignedFn.instr sumCode) = true := by decide +kernel

/-- ... or only 2-aligned. -/
def halfAlignedFn : Fn := { sum with sig := { sumSig with pre := .dvd 2 p } }
theorem sum_half_aligned : halfAlignedFn.check sumCode = false := by decide +kernel
example : halfAlignedFn.instr sumCode 9 = false := by decide +kernel

/-- A measure that does not decrease: `n` alone, or `i`, which grows. -/
def constMeasFn : Fn := { sum with loops := [{ head := 2, last := 12, vars := [21], meas := n }] }
theorem sum_const_meas : constMeasFn.check sumCode = false := by decide +kernel
example : constMeasFn.structOk = true := by decide +kernel
example : constMeasFn.instr sumCode 12 = false := by decide +kernel
example : (List.range 12).all (constMeasFn.instr sumCode) = true := by decide +kernel

def upMeasFn : Fn := { sum with loops := [{ head := 2, last := 12, vars := [21], meas := i }] }
theorem sum_up_meas : upMeasFn.check sumCode = false := by decide +kernel
example : upMeasFn.instr sumCode 12 = false := by decide +kernel

/-- A backward edge to a point that is no loop's head. -/
def noLoopFn : Fn := { sum with loops := [] }
theorem sum_no_loop : noLoopFn.check sumCode = false := by decide +kernel
example : noLoopFn.instr sumCode 12 = false := by decide +kernel

/-- A loop that makes no progress: the step `c.addi a5, 1` is `c.addi a4, 1`, so `i` stays, and the
    measure `n − i` with it. The record follows the rules. -/
def spinCode : Code := { sumCode with halves := sumCode.halves.set! 10 0x0705 }
example : spinCode.fetch 0x42006268 = some ⟨.iop .addi a4 a4 1, 2⟩ := by decide
def spinTypes : List (Nat × Ty) :=
  let S10 := (sumTypes.lookup 10).getD T0
  let S11 := S10.setReg a4 ⟨1, [(1, 22)]⟩
  let S12 := S11.setReg a4 ⟨1, [(1, 22), (1, 30)]⟩
  sumTypes.map fun q => if q.1 = 11 then (11, S11) else if q.1 = 12 then (12, S12) else q
def spinFn : Fn := { sum with types := spinTypes }
theorem sum_spin : spinFn.check spinCode = false := by decide +kernel
example : (List.range 12).all (spinFn.instr spinCode) = true := by decide +kernel
example : spinFn.instr spinCode 12 = false := by decide +kernel

/-- A store: the `lw` is a `c.sw a3, 0(a3)`. The borrow is read-only, so no range can be written. -/
def storeCode : Code := { sumCode with halves := sumCode.halves.set! 9 0xc294 }
example : storeCode.fetch 0x42006266 = some ⟨.store .sw a3 a3 0, 2⟩ := by decide
theorem sum_store : sum.check storeCode = false := by decide +kernel
example : sum.instr storeCode 9 = false := by decide +kernel
example : (List.range 9).all (sum.instr storeCode) = true := by decide +kernel

/-- A load through a register the capability says nothing of: `c.lw a3, 0(a4)`, with a4 the sum. -/
def wildCode : Code := { sumCode with halves := sumCode.halves.set! 9 0x4314 }
example : wildCode.fetch 0x42006266 = some ⟨.load .lw a3 a4 0, 2⟩ := by decide
theorem sum_wild : sum.check wildCode = false := by decide +kernel
example : sum.instr wildCode 9 = false := by decide +kernel

/-- A read-write borrow is in the profile (unit U7); the loads of `nc_sum` read it as well as a
    read-only one, and the function still has no store. -/
def rwFn : Fn := { sum with sig := { sumSig with borrow := [borrowOf p (n.smul 4) .rw] } }
theorem sum_rw : rwFn.check sumCode = true := by decide +kernel
example : rwFn.structOk = true := by decide +kernel
theorem sum_rw_meets (T : TokEnv) : Meets sumCode [(0x42006254, 26)] 0x42006254 T rwFn.sig :=
  rwFn.check_sound sumCode T sum_rw

/-- A capability that lets the caller pass the whole address space is fine as a claim, but one with
    a range that is not tied to parameters is not: `bytes[4q]` with `q` unbound. -/
def freeFn : Fn := { sum with sig := { sumSig with borrow := [borrowOf p ((IExpr.var 9).smul 4) .ro] } }
theorem sum_free : freeFn.check sumCode = false := by decide +kernel
example : freeFn.structOk = false := by decide +kernel

end TypedTests.RV32Sum
