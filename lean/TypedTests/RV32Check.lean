import NoCompiler.RV32.Sound.Main
import NoCompiler.RV32.Image

/-
The RV32 checker (NoCompiler/RV32/Check.lean) on two leaf functions cut from the ESP32-C61
fixture (tests/rv32/fixtures/esp32c61.elf, built by examples/rv32/esp-idf), each with a
hand-written record and a safety-only signature:

* `nc_qmul` (0x4200626e, 16 bytes, `mul`, `mulh`, `srli`, `slli`, `add`, `ret`): the entry is 2 mod 4,
  which the RV64 checker's `structOk` rejects; here the points are parcel indices (0, 2, 4, 5, 6, 7:
  the first two instructions are 32 bits wide).
* `nc_pixel_index` (0x40801888, 26 bytes): two `beqz` to the same join, a 32-bit `sltiu` and `mul`
  among 16-bit instructions (points 0, 2, 3, 5, 6, 7, 9, 10, 11, 12).

The parcels are the output of `nocompiler safe disasm FILE --function NAME --lean`.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Check
open NoCompiler.RV32
open NoCompiler.Typed (Sig IExpr Constr Var)

/-! ## The records' common parts -/

/-- The variables of the kept registers: 2 to 17, after the parameters 0 and 1. -/
def keptVars : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 2 + i)

def keptTy : List (Reg × IExpr) := keptVars.map fun (r, x) => (r, .var x)

/-- `0 ≤ x < 2^32`: what the checker records for an unknown word. -/
def word (x : Var) : List Constr := [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32))]

def a0 : Reg := 10
def a1 : Reg := 11
def a5 : Reg := 15

/-- `in a0: int(p0), a1: int(p1)`, `out a0: int(o)`: safe, with no claim about the value. -/
def sig : Sig :=
  { params := [0, 1], inRegs := [(a0, .var 0), (a1, .var 1)], outVars := [20],
    outRegs := [(a0, .var 20)] }

/-- The type at the entry. -/
def T0 : Ty := ⟨[(a0, .var 0), (a1, .var 1)] ++ keptTy, [.tt], .search, [], false, none⟩

/-! ## nc_qmul -/

def qmulCode : Code :=
  Code.single 0x4200626e #[
    0x07b3, 0x02b5, 0x1533, 0x02b5, 0x83c1, 0x0542, 0x953e, 0x8082]

/-- mul a5, a0, a1 / mulh a0, a0, a1 / srli a5, a5, 16 / slli a0, a0, 16 / add a0, a0, a5 / ret -/
example : qmulCode.fetch 0x4200626e = some ⟨.rop .mul a5 a0 a1, 4⟩ := by decide
example : qmulCode.fetch 0x42006272 = some ⟨.rop .mulh a0 a0 a1, 4⟩ := by decide
example : qmulCode.fetch 0x42006276 = some ⟨.shift .srli a5 a5 16, 2⟩ := by decide
example : qmulCode.fetch 0x42006278 = some ⟨.shift .slli a0 a0 16, 2⟩ := by decide
example : qmulCode.fetch 0x4200627a = some ⟨.rop .add a0 a0 a5, 2⟩ := by decide
example : qmulCode.fetch 0x4200627c = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- The record: after `mul`, a5 is the fresh 30; after `mulh`, a0 is 31; after `srli`, a5 is 32;
    `slli` gives a0 = 2^16 · 31; `add` gives 2^16 · 31 + 32. -/
def qmulTypes : List (Nat × Ty) :=
  let S2 := (T0.setReg a5 (.var 30)).addFacts (word 30)
  let S4 := (S2.setReg a0 (.var 31)).addFacts (word 31)
  let S5 := (S4.setReg a5 (.var 32)).addFacts (word 32)
  let S6 := S5.setReg a0 ⟨0, [(65536, 31)]⟩
  let S7 := S6.setReg a0 ⟨0, [(65536, 31), (1, 32)]⟩
  [(0, T0), (2, S2), (4, S4), (5, S5), (6, S6), (7, S7)]

def qmul : Fn :=
  { sig := sig, entry := 0x4200626e, size := 8, regVar := keptVars, types := qmulTypes, fresh := 30 }

theorem qmul_check : qmul.check qmulCode = true := by decide +kernel

/-- `nc_qmul` meets its signature (safety only), for every meaning of tokens: the soundness theorem
    applied to the record. The code region is the 16 bytes from `0x4200626e`. -/
theorem qmul_meets (T : TokEnv) : Meets qmulCode [(0x4200626e, 16)] 0x4200626e T sig :=
  qmul.check_sound qmulCode T qmul_check rfl

/-- info: 'TypedTests.RV32Check.qmul_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms qmul_meets

/-! ### Negative variants of nc_qmul -/

/-- The same record on the image with parcel `i` replaced. -/
def qmulWith (i : Nat) (p : Half) : Code := qmulCode.setHalf i p

/-- A function that does not return through `ra`: the last parcel is `c.jr a0`. -/
def qmulJrA0 : Code := qmulWith 7 0x8502
example : qmulJrA0.fetch 0x4200627c = some ⟨.jalr 0 10 0, 2⟩ := by decide
theorem qmul_jrA0 : qmul.check qmulJrA0 = false := by decide +kernel
/-- ... and it is the instruction that is refused, not the record. -/
example : (List.range 7).all (qmul.instr qmulJrA0) = true := by decide +kernel
example : qmul.instr qmulJrA0 7 = false := by decide +kernel

/-- A function that overwrites s0: `add a0, a0, a5` is replaced by `c.li s0, 5`, and the record
    follows the rules (s0 is 5 from there on, a0 stays 2^16 · 31). -/
def qmulS0 : Code := qmulWith 6 0x4415
example : qmulS0.fetch 0x4200627a = some ⟨.iop .addi 8 0 5, 2⟩ := by decide

def qmulS0Types : List (Nat × Ty) :=
  let S6 := (qmulTypes.lookup 6).getD T0
  qmulTypes.map fun p => if p.1 = 7 then (7, S6.setReg 8 (.lit 5)) else p
def qmulS0Fn : Fn := { qmul with types := qmulS0Types }
theorem qmul_s0 : qmulS0Fn.check qmulS0 = false := by decide +kernel
example : (List.range 7).all (qmulS0Fn.instr qmulS0) = true := by decide +kernel
example : qmulS0Fn.instr qmulS0 7 = false := by decide +kernel

/-- An infinite loop: the last parcel is `c.j 0` (a jump to itself). Every edge must go forward. -/
def qmulSpin : Code := qmulWith 7 0xa001
example : qmulSpin.fetch 0x4200627c = some ⟨.jal 0 0, 2⟩ := by decide
theorem qmul_spin : qmul.check qmulSpin = false := by decide +kernel
example : qmul.instr qmulSpin 7 = false := by decide +kernel

/-- A signature the function does not meet: an exit constraint that is never true. -/
def qmulFalse : Fn := { qmul with sig := { sig with post := .ff } }
theorem qmul_post_ff : qmulFalse.check qmulCode = false := by decide +kernel
example : qmulFalse.structOk = true := by decide +kernel
example : qmulFalse.instr qmulCode 7 = false := by decide +kernel

/-- An `out` register the function does not give a type for... a2 is never written. -/
def qmulA2 : Fn := { qmul with sig := { sig with outRegs := [(12, .var 20)] } }
theorem qmul_out_a2 : qmulA2.check qmulCode = false := by decide +kernel
example : qmulA2.structOk = true := by decide +kernel
example : qmulA2.instr qmulCode 7 = false := by decide +kernel

/-- An entry that is not 2-aligned. -/
def qmulOdd : Fn := { qmul with entry := 0x4200626f }
theorem qmul_odd : qmulOdd.check qmulCode = false := by decide +kernel
example : qmulOdd.structOk = false := by decide +kernel
example : qmul.structOk = true := by decide +kernel

/-- A point that is not the start of an instruction: parcel 1 is the second half of the `mul`. -/
def qmulMid : Fn := { qmul with types := qmulTypes ++ [(1, T0)] }
theorem qmul_mid : qmulMid.check qmulCode = false := by decide +kernel
example : qmulMid.structOk = true := by decide +kernel
example : qmulMid.pointsOk qmulCode = false := by decide +kernel
example : qmul.pointsOk qmulCode = true := by decide +kernel

/-- A start of an instruction without a type. -/
def qmulMissing : Fn := { qmul with types := qmulTypes.filter (·.1 != 5) }
theorem qmul_missing : qmulMissing.check qmulCode = false := by decide +kernel
example : qmulMissing.pointsOk qmulCode = false := by decide +kernel

/-! ## nc_pixel_index -/

def pixelCode : Code :=
  Code.single 0x40801888 #[
    0x3793, 0x0055, 0xcb89, 0xb793, 0x0055, 0xc791, 0x4795, 0x85b3,
    0x02f5, 0x952e, 0x8082, 0x557d, 0x8082]

/-- sltiu a5, a0, 5 / beqz a5, L / sltiu a5, a1, 5 / beqz a5, L / li a5, 5 / mul a1, a1, a5 /
    add a0, a0, a1 / ret / L: li a0, -1 / ret -/
example : pixelCode.fetch 0x40801888 = some ⟨.iop .sltiu a5 a0 5, 4⟩ := by decide
example : pixelCode.fetch 0x4080188c = some ⟨.branch .beq a5 0 18, 2⟩ := by decide
example : pixelCode.fetch 0x4080188e = some ⟨.iop .sltiu a5 a1 5, 4⟩ := by decide
example : pixelCode.fetch 0x40801892 = some ⟨.branch .beq a5 0 12, 2⟩ := by decide
example : pixelCode.fetch 0x40801894 = some ⟨.iop .addi a5 0 5, 2⟩ := by decide
example : pixelCode.fetch 0x40801896 = some ⟨.rop .mul a1 a1 a5, 4⟩ := by decide
example : pixelCode.fetch 0x4080189a = some ⟨.rop .add a0 a0 a1, 2⟩ := by decide
example : pixelCode.fetch 0x4080189c = some ⟨.jalr 0 1 0, 2⟩ := by decide
example : pixelCode.fetch 0x4080189e = some ⟨.iop .addi a0 0 (-1), 2⟩ := by decide
example : pixelCode.fetch 0x408018a0 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- The two branches go to the join at 11, whose type keeps only the kept registers. -/
def pixelTypes : List (Nat × Ty) :=
  let S2 := (T0.setReg a5 (.var 30)).addFacts (word 30)
  let S5 := (S2.setReg a5 (.var 31)).addFacts (word 31)
  let S7 : Ty := ⟨(S5.setReg a5 (.lit 5)).regs, [.tt], .search, [], false, none⟩
  let S9 := S7.setReg a1 ⟨0, [(5, 1)]⟩
  let S10 := S9.setReg a0 ⟨0, [(1, 0), (5, 1)]⟩
  let S11 : Ty := ⟨keptTy, [.tt], .search, [], false, none⟩
  let S12 := S11.setReg a0 (.lit (-1))
  [(0, T0), (2, S2), (3, S2), (5, S5), (6, S5), (7, S7), (9, S9), (10, S10), (11, S11), (12, S12)]

def pixel : Fn :=
  { sig := sig, entry := 0x40801888, size := 13, regVar := keptVars, types := pixelTypes, fresh := 30 }

theorem pixel_check : pixel.check pixelCode = true := by decide +kernel

/-- `nc_pixel_index` meets its signature (safety only), for every meaning of tokens. -/
theorem pixel_meets (T : TokEnv) : Meets pixelCode [(0x40801888, 26)] 0x40801888 T sig :=
  pixel.check_sound pixelCode T pixel_check rfl

/-- info: 'TypedTests.RV32Check.pixel_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pixel_meets

/-! ### Negative variants of nc_pixel_index -/

/-- A branch into the middle of a 32-bit instruction: the first `beqz` goes 4 bytes on, to the
    second parcel of the next `sltiu` (parcel 4), which has no type. -/
def pixelMid : Code := pixelCode.setHalf 2 0xc391
example : pixelMid.fetch 0x4080188c = some ⟨.branch .beq a5 0 4, 2⟩ := by decide
theorem pixel_mid : pixel.check pixelMid = false := by decide +kernel
example : pixel.instr pixelMid 2 = false := by decide +kernel
/-- ... and a type recorded at parcel 4 does not help: it is not the start of an instruction. -/
def pixelMidTyped : Fn := { pixel with types := pixelTypes ++ [(4, T0)] }
theorem pixel_mid_typed : pixelMidTyped.check pixelMid = false := by decide +kernel
example : pixelMidTyped.pointsOk pixelMid = false := by decide +kernel

/-- A signature the function does not meet: `a0 ≡ a1` on exit, with nothing known of either. -/
def pixelWrong : Fn :=
  { pixel with sig := { sig with outRegs := [(a0, .var 20)], post := .eq (.var 20) (.var 1) } }
theorem pixel_wrong : pixelWrong.check pixelCode = false := by decide +kernel
example : pixelWrong.structOk = true := by decide +kernel

-- U139: c.j +4 skips an actual zero parcel. No type may be supplied for
-- the gap, and neither c.j +2 nor a fallthrough may enter it.
private def padTy : Ty := { regs := keptTy, facts := [] }
private def padFn : Fn :=
  { sig := { params := [], inRegs := [] }, entry := 0x40800000, size := 3,
    regVar := keptVars, types := [(0, padTy), (2, padTy)], fresh := 30 }
private def padImage (jump gap : Half) := Code.single padFn.entry #[jump, gap, 0x8082]

example : padFn.check (padImage 0xa011 0) = true := by decide +kernel
example : padFn.check (padImage 0xa009 0) = false := by decide +kernel
example : padFn.check (padImage 0x0001 0) = false := by decide +kernel
example : padFn.pointsOk (padImage 0xa011 0xffff) = false := by decide +kernel
example : ({ padFn with types := [(0, padTy), (1, padTy), (2, padTy)] } : Fn).pointsOk
    (padImage 0xa011 0) = false := by decide +kernel

end TypedTests.RV32Check
