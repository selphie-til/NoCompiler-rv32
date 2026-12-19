import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
Stores to the peripheral window (unit U14c, docs/rv32/u14-periph-design.md): the checker accepts a
`sw` whose address it shows to be a 4-aligned word of `[0x60000000, 0x600D0000)` apart from every
block of `ioDeny` (`Fn.ioStoreOk`). Nothing is recorded of the value written, and the type does not
change.

* `spi_flash_encryption_hal_disable` (0x40801e1e, IRAM, the real bytes of the ESP32-C61 fixture):
  `lui a4, 0x60095` (HP_SYSTEM), `c.lw a5, 0(a4)`, `c.andi a5, -2`, `c.sw a5, 0(a4)`, `ret`. It
  meets the safety-only signature.
* `esp_cache_err_clear_active_err` (0x4200129e, flash, real bytes): `sw a4, 364(a5)` to
  `0x600C816C`, CACHE's L1_CACHE_ACS_FAIL_INT_CLR, a word unit U21a cut out of the CACHE block: it
  meets the safety-only signature. The same bytes with `sw a4, 4(a5)`, to `0x600C8004`
  (L1_CACHE_CTRL, still denied), are refused at the store.
* Hand-written (llvm-mc `-triple=riscv32 -mattr=+m,+c`): `sw a0` to the words just before and after
  the run MSPI0 + MSPI1 (accepted) and to its first and last word (refused); `sb` and `sh` to a
  word a `sw` may write (refused); `c.sw a1, 0(a0)` with the entry constraint
  `0x60095000 ≤ p ∧ p + 4 ≤ 0x60096000 ∧ 4 ∣ p` (accepted), and with a range that reaches the
  first word of TEE (refused).
* `ioStoreOk` on constant addresses: the first and last word of every block of `ioDeny`, the words
  just outside each run of adjacent blocks, the words around the ones unit U21a opened, the end of
  the window, a misaligned word, widths 1 and 2.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32IoStore
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def a4 : Reg := 14

/-- No parameters, safety only. -/
def sig0 : Sig := { params := [], inRegs := [], outVars := [], outRegs := [] }

/-- The type at the entry of a function without parameters. -/
def E0 : Ty := ⟨keptTy, [], .search, [], false, none⟩

/-! ## spi_flash_encryption_hal_disable -/

def disableCode : Code := Code.single 0x40801e1e #[0x5737, 0x6009, 0x431c, 0x9bf9, 0xc31c, 0x8082]

example : disableCode.fetch 0x40801e1e = some ⟨.lui a4 0x60095, 4⟩ := by decide
example : disableCode.fetch 0x40801e22 = some ⟨.load .lw a5 a4 0, 2⟩ := by decide
example : disableCode.fetch 0x40801e24 = some ⟨.iop .andi a5 a5 (-2), 2⟩ := by decide
example : disableCode.fetch 0x40801e26 = some ⟨.store .sw a4 a5 0, 2⟩ := by decide
example : disableCode.fetch 0x40801e28 = some ⟨.jalr 0 1 0, 2⟩ := by decide

def disable : Fn :=
  let S2 := E0.setReg a4 (.lit 0x60095000)
  let S3 := (S2.setReg a5 (.var 30)).addFacts (word 30)
  let S4 := (S3.setReg a5 ((IExpr.var 30).sub (.var 31))).addFacts
    [.le (.lit 0) (.var 31), .lt (.var 31) (.lit 2), .dvd 2 ((IExpr.var 30).sub (.var 31))]
  { sig := sig0, entry := 0x40801e1e, size := 6, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, S2), (3, S3), (4, S4), (5, S4)] }

theorem disable_check : disable.check disableCode = true := by decide +kernel

/-- `spi_flash_encryption_hal_disable` meets its signature on its 12 bytes: it reads a word of
    HP_SYSTEM and writes a word back to the same register. -/
theorem disable_meets (T : TokEnv) :
    Meets disableCode [(0x40801e1e, 12)] 0x40801e1e T sig0 :=
  disable.check_sound disableCode T disable_check rfl

/-- info: 'TypedTests.RV32IoStore.disable_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disable_meets

/-! ## esp_cache_err_clear_active_err: a store to CACHE -/

def clearCode : Code :=
  Code.single 0x4200129e #[0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa623, 0x16e7, 0x8082]

example : clearCode.fetch 0x420012a8 = some ⟨.store .sw a5 a4 364, 4⟩ := by decide

def clear : Fn :=
  let S2 := E0.setReg a5 (.lit 0x600C8000)
  let S5 := S2.setReg a4 (.lit 31)
  { sig := sig0, entry := 0x4200129e, size := 8, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, S2), (4, S2), (5, S5), (7, S5)] }

/-- Accepted (unit U21a): `0x600C816C`, L1_CACHE_ACS_FAIL_INT_CLR, is a word a store may write. -/
theorem clear_check : clear.check clearCode = true := by decide +kernel

/-- `esp_cache_err_clear_active_err` meets its signature on its 16 bytes: it writes `0x1F` to the
    register that clears the cache access error interrupt. -/
theorem clear_meets (T : TokEnv) :
    Meets clearCode [(0x4200129e, 16)] 0x4200129e T sig0 :=
  clear.check_sound clearCode T clear_check rfl

/-- info: 'TypedTests.RV32IoStore.clear_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clear_meets

/-- The same bytes with `sw a4, 4(a5)` (llvm-mc `-triple=riscv32 -mattr=+m`): `0x600C8004`,
    L1_CACHE_CTRL, a word of CACHE that stays denied. -/
def ctrlCode : Code :=
  Code.single 0x4200129e #[0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa223, 0x00e7, 0x8082]

example : ctrlCode.fetch 0x420012a8 = some ⟨.store .sw a5 a4 4, 4⟩ := by decide

/-- Refused at the store: `0x600C8004` lies in CACHE. -/
example : clear.check ctrlCode = false := by decide +kernel
example : clear.instr ctrlCode 4 = true := by decide +kernel
example : clear.instr ctrlCode 5 = false := by decide +kernel

/-! ## The edges of the run MSPI0 + MSPI1, `[0x60002000, 0x60004000)` -/

/-- `lui a5, 0x6000N` (its low parcel `lo`), then `st`, then `ret`. -/
def wordCode (lo : Half) (st : List Half) : Code :=
  Code.single 0x42000000 (#[lo, 0x6000] ++ st.toArray ++ #[0x8082])

/-- `sw a0, -4(a5)`, 4 bytes. -/
def swm4 : List Half := [0xae23, 0xfea7]
/-- `c.sw a0, 0(a5)`. -/
def csw0 : List Half := [0xc388]
/-- `sb a0, 0(a5)`. -/
def sb0 : List Half := [0x8023, 0x00a7]
/-- `sh a0, 0(a5)`. -/
def sh0 : List Half := [0x9023, 0x00a7]

/-- `0x60001FFC`: the last word of UART1, before MSPI0. -/
def beforeCode : Code := wordCode 0x27b7 swm4
/-- `0x60004000`: the first word of I2C, after MSPI1. -/
def afterCode : Code := wordCode 0x47b7 csw0
/-- `0x60002000`: the first word of MSPI0. -/
def firstCode : Code := wordCode 0x27b7 csw0
/-- `0x60003FFC`: the last word of MSPI1. -/
def lastCode : Code := wordCode 0x47b7 swm4

example : beforeCode.fetch 0x42000000 = some ⟨.lui a5 0x60002, 4⟩ := by decide
example : beforeCode.fetch 0x42000004 = some ⟨.store .sw a5 a0 (-4), 4⟩ := by decide
example : afterCode.fetch 0x42000000 = some ⟨.lui a5 0x60004, 4⟩ := by decide
example : afterCode.fetch 0x42000004 = some ⟨.store .sw a5 a0 0, 2⟩ := by decide

/-- The record of `lui a5, base`, a store of `len` parcels, `ret`. -/
def wordFn (base : Int) (len : Nat) : Fn :=
  let S2 := E0.setReg a5 (.lit base)
  { sig := sig0, entry := 0x42000000, size := 3 + len, regVar := keptVars, fresh := 30,
    types := [(0, E0), (2, S2), (2 + len, S2)] }

theorem before_check : (wordFn 0x60002000 2).check beforeCode = true := by decide +kernel
theorem after_check : (wordFn 0x60004000 1).check afterCode = true := by decide +kernel
example : (wordFn 0x60002000 1).check firstCode = false := by decide +kernel
example : (wordFn 0x60002000 1).instr firstCode 2 = false := by decide +kernel
example : (wordFn 0x60004000 2).check lastCode = false := by decide +kernel
example : (wordFn 0x60004000 2).instr lastCode 2 = false := by decide +kernel

/-! ## Widths 1 and 2 -/

/-- `lui a5, 0x60095`, `sb a0, 0(a5)` or `sh a0, 0(a5)`, `ret`: HP_SYSTEM, a word a `sw` may write. -/
def byteCode : Code := Code.single 0x42000000 (#[0x57b7, 0x6009] ++ sb0.toArray ++ #[0x8082])
def halfCode : Code := Code.single 0x42000000 (#[0x57b7, 0x6009] ++ sh0.toArray ++ #[0x8082])

example : byteCode.fetch 0x42000004 = some ⟨.store .sb a5 a0 0, 4⟩ := by decide
example : halfCode.fetch 0x42000004 = some ⟨.store .sh a5 a0 0, 4⟩ := by decide

example : (wordFn 0x60095000 2).check byteCode = false := by decide +kernel
example : (wordFn 0x60095000 2).instr byteCode 2 = false := by decide +kernel
example : (wordFn 0x60095000 2).check halfCode = false := by decide +kernel
example : (wordFn 0x60095000 2).instr halfCode 2 = false := by decide +kernel

/-! ## A parameter address -/

/-- `c.sw a1, 0(a0)`, `ret`. -/
def paramCode : Code := Code.single 0x42000000 #[0xc10c, 0x8082]

example : paramCode.fetch 0x42000000 = some ⟨.store .sw a0 a1 0, 2⟩ := by decide

/-- `in a0: int(p), a1: int(v)` with the entry constraint `lo ≤ p ∧ p + 4 ≤ hi ∧ 4 ∣ p`. -/
def paramSig (lo hi : Int) : Sig :=
  { params := [0, 1], inRegs := [(a0, .var 0), (a1, .var 1)], outVars := [], outRegs := [],
    pre := .and (.le (.lit lo) (.var 0))
      (.and (.le ((IExpr.var 0).add (.lit 4)) (.lit hi)) (.dvd 4 (.var 0))) }

def paramFn (lo hi : Int) : Fn :=
  let T : Ty := ⟨[(a0, .var 0), (a1, .var 1)] ++ keptTy, [], .search, [], false, none⟩
  { sig := paramSig lo hi, entry := 0x42000000, size := 2, regVar := keptVars, fresh := 30,
    types := [(0, T), (1, T)] }

/-- HP_SYSTEM, `[0x60095000, 0x60096000)`: every block is apart from it, by entailment. -/
theorem param_check : (paramFn 0x60095000 0x60096000).check paramCode = true := by decide +kernel

theorem param_meets (T : TokEnv) :
    Meets paramCode [(0x42000000, 4)] 0x42000000 T (paramSig 0x60095000 0x60096000) :=
  (paramFn 0x60095000 0x60096000).check_sound paramCode T param_check rfl

/-- info: 'TypedTests.RV32IoStore.param_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms param_meets

/-- Refused: `p` may be `0x60098000`, the first word of TEE. -/
example : (paramFn 0x60097000 0x60098004).check paramCode = false := by decide +kernel
/-- Accepted: the range ends at TEE's first byte. -/
example : (paramFn 0x60097000 0x60098000).check paramCode = true := by decide +kernel

/-! ## `ioStoreOk` on constant addresses -/

/-- The first and the last word of every block of `ioDeny` are refused. -/
example : ioDeny.all (fun r => !disable.ioStoreOk E0 (.lit r.base.toNat) 4 &&
    !disable.ioStoreOk E0 (.lit (r.base.toNat + r.size - 4)) 4) = true := by decide +kernel

/-- The words just before and just after each run of adjacent ranges of `ioDeny` are accepted (the
    last run, from CACHE + `0x170`, ends at the end of the window). Between CPU_APM and PMU these are
    the clock registers of MODEM_SYSCON (+ `0x4`, + `0x14`) and MODEM_LPCON (+ `0x4` to + `0xF`,
    + `0x18`), unit U18c. Inside MSPI0, INTPRI and CACHE these are the words of unit U21a: MSPI0
    + `0x344` (XTS_DESTINATION), + `0x354` (XTS_DESTROY), + `0x38C` (XTS_PSEUDO_ROUND_CONF), INTPRI
    + `0x90` (CPU_INTR_FROM_CPU_0) and CACHE + `0x16C` (L1_CACHE_ACS_FAIL_INT_CLR). -/
example : [0x60001FFC, 0x60002344, 0x60002354, 0x6000238C, 0x60004000, 0x6000FFFC, 0x60013000,
    0x60019FFC, 0x6001B000, 0x6007FFFC, 0x60089000, 0x60091FFC, 0x60095000, 0x60097FFC, 0x600A9C04,
    0x600A9C14, 0x600AF004, 0x600AF008, 0x600AF00C, 0x600AF018, 0x600B0000, 0x600B1BFC, 0x600B2800,
    0x600B33FC, 0x600B4000, 0x600C1FFC, 0x600C5090, 0x600C816C].all
    (fun (c : Int) => disable.ioStoreOk E0 (.lit c) 4) = true := by decide +kernel

/-- Refused (unit U21a): the registers next to the words U21a opened, and the ones the design keeps
    denied: MSPI0's XTS_LINESIZE (+ `0x340`), XTS_PHYSICAL_ADDRESS (+ `0x348`), XTS_TRIGGER
    (+ `0x34C`), XTS_RELEASE (+ `0x350`), XTS_STATE (+ `0x358`), MMU_ITEM_CONTENT (+ `0x37C`),
    MMU_ITEM_INDEX (+ `0x380`), DPA_CTRL (+ `0x388`) and the word after XTS_PSEUDO_ROUND_CONF
    (+ `0x390`); INTPRI + `0x8C` and CPU_INTR_FROM_CPU_1 (+ `0x94`); CACHE's L1_CACHE_CTRL (+ `0x4`),
    L1_CACHE_ACS_FAIL_INT_ENA (+ `0x168`) and L1_CACHE_ACS_FAIL_INT_RAW (+ `0x170`). -/
example : [0x60002340, 0x60002348, 0x6000234C, 0x60002350, 0x60002358, 0x6000237C, 0x60002380,
    0x60002388, 0x60002390, 0x600C508C, 0x600C5094, 0x600C8004, 0x600C8168, 0x600C8170].all
    (fun (c : Int) => !disable.ioStoreOk E0 (.lit c) 4) = true := by decide +kernel

/-- Refused (unit U18c): PAU's start register (REGDMA_CONF) and its REGDMA link addresses, the reset
    registers of MODEM_SYSCON (+ `0x10`) and MODEM_LPCON (+ `0x24`), the first reserved word after
    CPU_APM's 4 KB, and a word of I2C_ANA_MST. -/
example : [0x60093000, 0x6009300C, 0x600A9C10, 0x600AF024, 0x6009B000, 0x600AF800].all
    (fun (c : Int) => !disable.ioStoreOk E0 (.lit c) 4) = true := by decide +kernel

/-- The first word of the window, and the two targets of the design (HP_SYSTEM, LP_AON + 0x18). -/
example : [0x60000000, 0x60095000, 0x600B1018].all
    (fun (c : Int) => disable.ioStoreOk E0 (.lit c) 4) = true := by decide +kernel
/-- The word at the end of the window. -/
example : disable.ioStoreOk E0 (.lit 0x600D0000) 4 = false := by decide +kernel
/-- Two bytes in the window, two past its end (also misaligned, and in CACHE). -/
example : disable.ioStoreOk E0 (.lit 0x600CFFFE) 4 = false := by decide +kernel
/-- The word below the window. -/
example : disable.ioStoreOk E0 (.lit 0x5FFFFFFC) 4 = false := by decide +kernel
/-- A misaligned word of HP_SYSTEM. -/
example : disable.ioStoreOk E0 (.lit 0x60095002) 4 = false := by decide +kernel
/-- Widths 1 and 2 at a word a `sw` may write. -/
example : disable.ioStoreOk E0 (.lit 0x60095000) 1 = false := by decide +kernel
example : disable.ioStoreOk E0 (.lit 0x60095000) 2 = false := by decide +kernel

end TypedTests.RV32IoStore
