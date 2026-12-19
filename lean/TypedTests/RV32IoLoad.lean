import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
Loads from the peripheral window (unit U14b, docs/rv32/u14-periph-design.md): the checker accepts a
`lw` whose address it shows to be a 4-aligned word of `[0x60000000, 0x600D0000)` (`Fn.ioLoadOk`), and
the destination is a fresh unknown word, every time (`Perm.Havoc` makes the window arbitrary after
every step, so a second read of the same register is unrelated to the first).

* `efuse_hal_get_minor_chip_version` (0x40800718, IRAM, the real bytes of the ESP32-C61 fixture):
  `lui a5, 0x600b5`, `addi a5, a5, -2048`, `lw a0, 76(a5)` (EFUSE0 + 0x4C), `andi a0, a0, 15`, `ret`.
  It returns a value below 16; `check_sound` gives `Meets`.
* `esp_hw_stack_guard_get_pc` (0x420017e8, flash): `lui a5, 0x600c2`, `lw a0, 64(a5)` (BUS_MONITOR,
  a block of `ioDeny`: reading it is allowed), `ret`. Safety only; the claim that the value is below
  16 is refused (no mask, so nothing bounds it).
* Hand-written (llvm-mc `-triple=riscv32 -mattr=+m,+c`): two reads of one register whose difference
  is claimed to be 0 (refused at `ret`); a read value used as an address (refused at the load); the
  last word of the window (accepted) and a word 2 bytes before the end (refused at the load).
* `ioLoadOk` on constant addresses, one conjunct at a time: the boundary word, the end of the window,
  the word below it, a misaligned word and a 2-byte load.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32IoLoad
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

/-- No parameters; `out a0: int(r)` with the exit constraint `post`. -/
def sigOut (post : Constr) : Sig :=
  { params := [], inRegs := [], outVars := [20], outRegs := [(a0, .var 20)], post := post }

/-- `0 ≤ r < 16`. -/
def below16 : Constr := .and (.le (.lit 0) (.var 20)) (.lt (.var 20) (.lit 16))

/-- The type at the entry of a function without parameters. -/
def E0 : Ty := ⟨keptTy, [], .search, [], false, none⟩

/-! ## efuse_hal_get_minor_chip_version -/

def minorCode : Code := Code.single 0x40800718 #[0x57b7, 0x600b, 0x8793, 0x8007, 0x47e8, 0x893d, 0x8082]

example : minorCode.fetch 0x40800718 = some ⟨.lui a5 0x600b5, 4⟩ := by decide
example : minorCode.fetch 0x4080071c = some ⟨.iop .addi a5 a5 (-2048), 4⟩ := by decide
example : minorCode.fetch 0x40800720 = some ⟨.load .lw a0 a5 76, 2⟩ := by decide
example : minorCode.fetch 0x40800722 = some ⟨.iop .andi a0 a0 15, 2⟩ := by decide
example : minorCode.fetch 0x40800724 = some ⟨.jalr 0 1 0, 2⟩ := by decide

def minorTypes : List (Nat × Ty) :=
  let S2 := E0.setReg a5 (.lit 0x600B5000)
  let S4 := E0.setReg a5 (.lit 0x600B4800)
  let S5 := (S4.setReg a0 (.var 30)).addFacts (word 30)
  let S6 : Ty := ⟨[(a0, .var 31)] ++ keptTy, [.le (.lit 0) (.var 31), .lt (.var 31) (.lit 16)], .search, [], false, none⟩
  [(0, E0), (2, S2), (4, S4), (5, S5), (6, S6)]

def minorWith (post : Constr) : Fn :=
  { sig := sigOut post, entry := 0x40800718, size := 7, regVar := keptVars, types := minorTypes,
    fresh := 30 }

def minor : Fn := minorWith below16

theorem minor_check : minor.check minorCode = true := by decide +kernel

/-- `efuse_hal_get_minor_chip_version` meets its signature on its 14 bytes: it reads one word of
    EFUSE0 and returns a value below 16. -/
theorem minor_meets (T : TokEnv) :
    Meets minorCode [(0x40800718, 14)] 0x40800718 T (sigOut below16) :=
  minor.check_sound minorCode T minor_check rfl

/-- info: 'TypedTests.RV32IoLoad.minor_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minor_meets

/-- Refused: the mask keeps 4 bits, so a value below 8 is not shown. -/
example : (minorWith (.and (.le (.lit 0) (.var 20)) (.lt (.var 20) (.lit 8)))).check minorCode = false := by
  decide +kernel

/-! ## esp_hw_stack_guard_get_pc -/

def guardCode : Code := Code.single 0x420017e8 #[0x27b7, 0x600c, 0x43a8, 0x8082]

example : guardCode.fetch 0x420017e8 = some ⟨.lui a5 0x600c2, 4⟩ := by decide
example : guardCode.fetch 0x420017ec = some ⟨.load .lw a0 a5 64, 2⟩ := by decide

def guardTypes : List (Nat × Ty) :=
  let S2 := E0.setReg a5 (.lit 0x600C2000)
  [(0, E0), (2, S2), (3, (S2.setReg a0 (.var 30)).addFacts (word 30))]

def guardWith (post : Constr) : Fn :=
  { sig := sigOut post, entry := 0x420017e8, size := 4, regVar := keptVars, types := guardTypes,
    fresh := 30 }

theorem guard_check : (guardWith .tt).check guardCode = true := by decide +kernel

theorem guard_meets (T : TokEnv) : Meets guardCode [(0x420017e8, 8)] 0x420017e8 T (sigOut .tt) :=
  (guardWith .tt).check_sound guardCode T guard_check rfl

/-- info: 'TypedTests.RV32IoLoad.guard_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guard_meets

/-- Refused: without a mask nothing bounds the word read; the load passes and `ret` fails. -/
example : (guardWith below16).check guardCode = false := by decide +kernel
example : (guardWith below16).instr guardCode 2 = true := by decide +kernel
example : (guardWith below16).instr guardCode 3 = false := by decide +kernel

/-! ## Two reads of one register -/

/-- `lui a5, 0x600b5`, `addi a5, a5, -2048`, `c.lw a1, 76(a5)`, `c.lw a0, 76(a5)`, `c.sub a0, a1`,
    `ret`. -/
def twiceCode : Code :=
  Code.single 0x42000000 #[0x57b7, 0x600b, 0x8793, 0x8007, 0x47ec, 0x47e8, 0x8d0d, 0x8082]

example : twiceCode.fetch 0x42000008 = some ⟨.load .lw a1 a5 76, 2⟩ := by decide
example : twiceCode.fetch 0x4200000a = some ⟨.load .lw a0 a5 76, 2⟩ := by decide
example : twiceCode.fetch 0x4200000c = some ⟨.rop .sub a0 a0 a1, 2⟩ := by decide

def twiceTypes : List (Nat × Ty) :=
  let S4 := E0.setReg a5 (.lit 0x600B4800)
  let S5 := (S4.setReg a1 (.var 30)).addFacts (word 30)
  let S6 := (S5.setReg a0 (.var 31)).addFacts (word 31)
  let S7 := S6.setReg a0 ((IExpr.var 31).sub (.var 30))
  [(0, E0), (2, E0.setReg a5 (.lit 0x600B5000)), (4, S4), (5, S5), (6, S6), (7, S7)]

/-- `out a0: int(r)` with `r` the exit value, and `out a0: int(0)`. -/
def twiceWith (out : IExpr) : Fn :=
  { sig := { params := [], inRegs := [], outVars := [20], outRegs := [(a0, out)] }, entry := 0x42000000,
    size := 8, regVar := keptVars, types := twiceTypes, fresh := 30 }

theorem twice_check : (twiceWith (.var 20)).check twiceCode = true := by decide +kernel

/-- Refused: the two reads are two fresh words, so their difference is not 0. -/
example : (twiceWith (.lit 0)).check twiceCode = false := by decide +kernel
example : (twiceWith (.lit 0)).instr twiceCode 6 = true := by decide +kernel
example : (twiceWith (.lit 0)).instr twiceCode 7 = false := by decide +kernel

/-! ## A read value is not a pointer -/

/-- `lui a5, 0x600b5`, `addi a5, a5, -2048`, `c.lw a0, 76(a5)`, `c.lw a0, 0(a0)`, `ret`. -/
def derefCode : Code := Code.single 0x42000000 #[0x57b7, 0x600b, 0x8793, 0x8007, 0x47e8, 0x4108, 0x8082]

example : derefCode.fetch 0x4200000a = some ⟨.load .lw a0 a0 0, 2⟩ := by decide

def deref : Fn :=
  let S4 := E0.setReg a5 (.lit 0x600B4800)
  let S5 := (S4.setReg a0 (.var 30)).addFacts (word 30)
  { sig := sigOut .tt, entry := 0x42000000, size := 7, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, E0.setReg a5 (.lit 0x600B5000)), (4, S4), (5, S5),
      (6, (S5.setReg a0 (.var 31)).addFacts (word 31))] }

/-- Refused at the second load: its address is an unknown word, in no range and not known to be in
    the window. -/
example : deref.check derefCode = false := by decide +kernel
example : deref.instr derefCode 4 = true := by decide +kernel
example : deref.instr derefCode 5 = false := by decide +kernel

/-! ## The end of the window -/

/-- `lui a5, 0x600d0`, `lw a0, off(a5)`, `ret`: the word at `0x600D0000 + off`. -/
def endCode (lo hi : Half) : Code := Code.single 0x42000000 #[0x07b7, 0x600d, lo, hi, 0x8082]

/-- `off = -4`: the last word of the window. -/
def lastCode : Code := endCode 0xa503 0xffc7
/-- `off = -2`: two bytes in the window, two past its end (and misaligned). -/
def straddleCode : Code := endCode 0xa503 0xffe7

example : lastCode.fetch 0x42000004 = some ⟨.load .lw a0 a5 (-4), 4⟩ := by decide
example : straddleCode.fetch 0x42000004 = some ⟨.load .lw a0 a5 (-2), 4⟩ := by decide

def endFn : Fn :=
  let S2 := E0.setReg a5 (.lit 0x600D0000)
  { sig := sigOut .tt, entry := 0x42000000, size := 5, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, S2), (4, (S2.setReg a0 (.var 30)).addFacts (word 30))] }

theorem last_check : endFn.check lastCode = true := by decide +kernel
example : endFn.check straddleCode = false := by decide +kernel
example : endFn.instr straddleCode 2 = false := by decide +kernel

/-! ## `ioLoadOk` on constant addresses -/

/-- The last word of the window. -/
example : minor.ioLoadOk E0 (.lit 0x600CFFFC) 4 = true := by decide +kernel
/-- The word at the end of the window: refused by the upper bound only. -/
example : minor.ioLoadOk E0 (.lit 0x600D0000) 4 = false := by decide +kernel
/-- The word below the window: refused by the lower bound only. -/
example : minor.ioLoadOk E0 (.lit 0x5FFFFFFC) 4 = false := by decide +kernel
/-- A misaligned word inside the window: refused by the alignment only. -/
example : minor.ioLoadOk E0 (.lit 0x600B484E) 4 = false := by decide +kernel
/-- A 2-byte load inside the window: refused by the width. -/
example : minor.ioLoadOk E0 (.lit 0x600B484C) 2 = false := by decide +kernel

end TypedTests.RV32IoLoad
