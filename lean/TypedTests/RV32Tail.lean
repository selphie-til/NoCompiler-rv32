import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Check

/-
Tail calls (unit U12, docs/rv32/u12-tail.md): `jal x0` or `jalr x0` to a callee of the table
(`Fn.tailOk`). On the real bytes of `flash_init_state` (0x40800554, IRAM) of the ESP32-C61 fixture
and its two callees:

    addi sp, sp, -16        -- point 0
    sw   ra, 12(sp)         -- point 1
    jal  ra, 0x408004b6     -- point 2: spi_flash_init_chip_state (a0 := 0; ret)
    lw   ra, 12(sp)         -- point 3
    addi sp, sp, 16         -- point 4
    jal  x0, 0x4080312a     -- point 5, 4 bytes: mspi_timing_flash_tuning (ret)

The frame is torn down before the jump (ra loaded back, sp at the entry sp), so the callee returns
to this function's caller, and its exit (nothing) gives this function's. The three functions are a
closed set (`Prog.ok`), and `Prog.sound` gives each `Meets` on its full region.

The refused tail calls (`tailOk = false` at point 5): a target that is not in the table (an empty
table among them, so a function with a tail call never has `callees = []`), sp not back at the entry
sp, ra or s0 not restored, a callee whose `stack` is larger than this function's, a callee whose
exit does not give this function's (`r ≤ 2` against `r ≤ 1`), a target in the ROM, and a `jalr x0`
through a register whose value is not a known constant; and a set whose tables make a cycle.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Tail
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def code : Code :=
  ⟨[⟨0x40800554, #[0x1141, 0xc606, 0x3fb9, 0x40b2, 0x0141, 0x206f, 0x3cd0]⟩,
    ⟨0x4080312a, #[0x8082]⟩, ⟨0x408004b6, #[0x4501, 0x8082]⟩]⟩

/-- The jump at point 5: `jal x0` to `mspi_timing_flash_tuning`. -/
def jump : Instr := .jal 0 0x2bcc

example : code.fetch 0x4080055e = some ⟨jump, 4⟩ := by decide
example : code.fetch 0x40800558 = some ⟨.jal Reg.ra 0x1fff5e, 2⟩ := by decide

def sigFs : Sig := { params := [], inRegs := [], stack := 16 }
def sigTun : Sig := { params := [], inRegs := [] }
def sigChip : Sig := { params := [], inRegs := [], outRegs := [(a0, .lit 0)] }

def domTun : Dom := [(0x4080312a, 2)]
def domChip : Dom := [(0x408004b6, 4)]

/-- `sp₀ + d`: the entry sp is variable 3 (`keptVars`). -/
def sp0 (d : Int) : IExpr := (IExpr.var 3).add (.lit d)

def drop (r : Reg) (S : Ty) : Ty := { S with regs := S.regs.filter (·.1 != r) }

def T0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
def T1 : Ty := T0.setReg Reg.sp (sp0 (-16))
/-- ra saved at `sp₀ − 4`. -/
def T2 : Ty := { T1 with slots := [(-4, .var 2)] }
/-- After the call: a0 is 0, ra is not known. -/
def T3 : Ty := (drop Reg.ra T2).setReg a0 (.lit 0)
def T4 : Ty := T3.setReg Reg.ra (.var 2)
/-- At the jump: the frame is torn down. -/
def T5 : Ty := { T4.setReg Reg.sp (.var 3) with slots := [] }

def table : List (Word × Sig × Dom) := [(0x408004b6, sigChip, domChip), (0x4080312a, sigTun, domTun)]

def fs : Fn :=
  { sig := sigFs, entry := 0x40800554, size := 7, regVar := keptVars,
    types := [(0, T0), (1, T1), (2, T2), (3, T3), (4, T4), (5, T5)], fresh := 30, callees := table }

def tun : Fn :=
  { sig := sigTun, entry := 0x4080312a, size := 1, regVar := keptVars, types := [(0, T0)], fresh := 30 }

def chip : Fn :=
  { sig := sigChip, entry := 0x408004b6, size := 2, regVar := keptVars,
    types := [(0, T0), (1, T0.setReg a0 (.lit 0))], fresh := 30 }

def prog : List Fn := [fs, tun, chip]

theorem chk : Prog.ok code prog = true := by decide +kernel

/-- `flash_init_state` meets its signature on its full region: it calls one callee, tail-calls the
    other, and returns to its caller through the second. -/
theorem fs_meets (T : TokEnv) : Meets code fs.fullDom fs.entry T fs.sig :=
  Prog.sound code T prog chk fs (by simp [prog])

/-- info: 'TypedTests.RV32Tail.fs_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fs_meets

example : fs.tailOk 5 T5 jump = true := by decide +kernel

/-! ## Refused tail calls -/

/-- The target is not in the table: the call graph must name it (`--function`). -/
example : { fs with callees := [(0x408004b6, sigChip, domChip)] }.tailOk 5 T5 jump = false := by
  decide +kernel
example : Prog.ok code [{ fs with callees := [(0x408004b6, sigChip, domChip)] }, tun, chip] = false := by
  decide +kernel
example : { fs with callees := [] }.tailOk 5 T5 jump = false := by decide +kernel

/-- sp is not back at the entry sp (the frame is still there). -/
example : fs.tailOk 5 T4 jump = false := by decide +kernel

/-- ra is not restored, or holds something else. -/
example : fs.tailOk 5 (drop Reg.ra T5) jump = false := by decide +kernel
example : fs.tailOk 5 (T5.setReg Reg.ra (.var 29)) jump = false := by decide +kernel

/-- s0 is not restored. -/
example : fs.tailOk 5 (T5.setReg 8 (.var 29)) jump = false := by decide +kernel

/-- The callee's stack does not fit in this function's (`stack 32` against `stack 16`). -/
example : { fs with callees := [(0x408004b6, sigChip, domChip), (0x4080312a, { sigTun with stack := 32 }, domTun)] }.tailOk
    5 T5 jump = false := by decide +kernel

/-- The exit: this function says `out a0: int(r) where r ≤ 1`. A callee with the same exit gives it;
    one that says `r ≤ 2` does not. -/
def outLe (x : Var) (n : Int) : Sig :=
  { params := [], inRegs := [], outVars := [x], outRegs := [(a0, .var x)], post := .le (.var x) (.lit n) }

def fsOut (n : Int) : Fn :=
  { fs with sig := { outLe 20 1 with stack := 16 },
            callees := [(0x408004b6, sigChip, domChip), (0x4080312a, outLe 0 n, domTun)] }

example : (fsOut 1).tailOk 5 T5 jump = true := by decide +kernel
example : (fsOut 2).tailOk 5 T5 jump = false := by decide +kernel

/-- A target in the ROM (`0x4070055e`) has no entry in the table. -/
example : fs.tailOk 5 T5 (.jal 0 0x100000) = false := by decide +kernel

/-- `jalr x0` through a register: refused when its value is not a known constant, accepted when it
    is the callee's address (as after `auipc`). -/
example : fs.tailOk 5 T5 (.jalr 0 a5 0) = false := by decide +kernel
example : fs.tailOk 5 (T5.setReg a5 (.var 29)) (.jalr 0 a5 0) = false := by decide +kernel
example : fs.tailOk 5 (T5.setReg a5 (.lit 0x4080312a)) (.jalr 0 a5 0) = true := by decide +kernel

/-- A cycle cannot be written: `Prog.ok` finds each callee of a table after its caller, so a tail
    target listed before the function, or a callee whose table names the function back, is refused. -/
example : Prog.ok code [tun, chip, fs] = false := by decide +kernel
example : Prog.ok code [fs, { tun with callees := [(fs.entry, fs.sig, fs.fullDom)] }, chip] = false := by
  decide +kernel

/-- A jump with link is a call, not a tail call. -/
example : fs.tailOk 5 T5 (.jal Reg.ra 0x2bcc) = false := by decide +kernel

end TypedTests.RV32Tail
