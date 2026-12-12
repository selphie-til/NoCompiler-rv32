import NoCompiler.RV32.Check

namespace TypedTests.RV32U24
open NoCompiler.RV32 NoCompiler.RV32.Interval
open NoCompiler.Typed (IExpr Constr)

#check Fn.check
#check Prog.ok

private def d : IExpr := .var 0

private def arm (base : Int) : Constr :=
  .and (.eq d (.lit base)) (.le (.lit 0) d)

private def alternatives : Nat → Constr
  | 0 => arm 0x60008000
  | n + 1 => .or (arm (0x60008000 + 0x1000 * (n + 1))) (alternatives n)

theorem compact : (boundsOf [alternatives 7]).length = 3 := by decide +kernel

private def timg : List Bound := boundsOf [.or (.eq d (.lit 0x60008000)) (.eq d (.lit 0x60009000))]

example : interval timg d = some (0x60008000, 0x60009000) := by decide +kernel
example : dvdFast timg 0x1000 d = true := by decide +kernel
theorem timg_store : Fn.ioFast timg (d.add (.lit 96)) 4 true = true := by decide +kernel
example : Fn.ioFast timg (d.add (.lit 97)) 4 true = false := by decide +kernel
example : Fn.ioFast [] (.lit 0x60002000) 4 true = false := by decide +kernel
example : Fn.ioFast [] (.lit 0x60002000) 4 false = true := by decide +kernel

private def fn : Fn :=
  { sig := { params := [], inRegs := [], outVars := [], outRegs := [] }
    entry := 0, size := 4, regVar := [], types := [], fresh := 2 }

private def empty : Ty := { regs := [], facts := [] }

example : (fn.access (fn.bounds empty) empty (.lit 0x1000) 4 false).isNone = true := by decide +kernel
example : Fn.sharedFacts [.le (.lit 8) d] [.le (.lit 0) (d.sub (.lit 8))] = true :=
  by decide +kernel

private def source : Ty := { regs := [(10, .var 1)], facts := [] }
private def target : Ty := { regs := [(10, .var 0)], facts := [] }
private def rename : NoCompiler.Typed.Subst := [(0, .var 1)]

example : Fn.edgeRename source target = some rename := by decide +kernel
example : fn.edgeOk0 (some 1) source target 2 rename = true := by decide +kernel
example : ({ fn with sig := { fn.sig with params := [0] } } : Fn).edgeOk0
    (some 1) source target 2 rename = false := by decide +kernel
example : ({ fn with loops := [⟨0, 3, [], .var 0⟩] } : Fn).edgeOk0
    (some 1) source target 2 rename = false := by decide +kernel

/-- info: 'TypedTests.RV32U24.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compact
/-- info: 'TypedTests.RV32U24.timg_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms timg_store
/-- info: 'NoCompiler.RV32.Interval.boundsOf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundsOf_sound
end TypedTests.RV32U24
