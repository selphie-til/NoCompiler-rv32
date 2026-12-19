import NoCompiler.RV32.Sound.Main
import TypedTests.RV32Check

/-
The arithmetic rules of the RV32 checker (unit U10, docs/rv32/u10-arith.md): `Instr.effect` (the rule
table), `Form.tyx` (the type each form gives the register it writes) and whole functions that use them,
each with a signature that states what the rule gives and a variant that claims more.

* Part 1: the rule table, instruction by instruction (`Instr.effect`).
* Part 2: `Form.tyx` on a concrete type, for every case of every rule: the linear forms (`lui`, `sub`,
  `xori -1`, `sll` and `mul` by a constant), the masks, the shifts, `remu`, the comparisons, the unknown
  word, and the cases a rule does not cover (a non-constant operand gives an unknown word).
* Part 3: straight-line machine-code functions. The record of
  each is not written by hand: `walk` decodes the code and applies `Fn.writeTy` to the effect of each
  instruction (the same function the checker's `succs` uses), so what is tested is the rule and its
  entailment, not a copy of it. Each function has `check = true` and `Meets` (from `check_sound`), and a
  variant with a stronger claim that is refused at the `ret` and nowhere before it.

The soundness of the rules is `Form.sound` and `Form.ty_sound` (NoCompiler/RV32/Sound/Arith.lean), used by
`write_sound`; `#print axioms` below shows the standard three.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Arith
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var)

def x : IExpr := .var 0
def y : IExpr := .var 1
def r : IExpr := .var 20
def v30 : IExpr := .var 30

/-! ## Part 1: the rule table -/

/-- The instructions that write an unknown word: no rule gives their result a relation. -/
def anyWord : List Instr :=
  [.rop .xor 10 11 12, .rop .sra 10 11 12,
   .rop .mulh 10 11 12, .rop .mulhsu 10 11 12]

example : anyWord.all (fun i => decide (∃ rd, i.effect = .write rd .any)) = true := by decide

/-- The rules with a form of their own, and the comparisons. -/
def ruleTable : List (Instr × Effect) :=
  [(.lui 15 0x12345#20, .write 15 (.const 0x12345000#32)),
   (.iop .xori 10 11 (-1#12), .write 10 (.xori 11 (-1#12))),
   (.iop .andi 10 11 7#12, .write 10 (.andi 11 7#12)),
   (.iop .slti 10 11 5#12, .write 10 (.slti 11 5#12)),
   (.iop .sltiu 10 11 5#12, .write 10 (.sltiu 11 5#12)),
   (.iop .ori 10 11 5#12, .write 10 (.ori 11 5#12)),
   (.shift .srli 10 11 4#5, .write 10 (.srli 11 4#5)),
   (.shift .srai 10 11 3#5, .write 10 (.srai 11 3#5)),
   (.rop .sub 10 11 12, .write 10 (.sub 11 12)),
   (.rop .sll 10 11 12, .write 10 (.sll 11 12)),
   (.rop .slt 10 11 12, .write 10 (.slt 11 12)),
   (.rop .sltu 10 11 12, .write 10 (.sltu 11 12)),
   (.rop .srl 10 11 12, .write 10 (.srl 11 12)),
   (.rop .and 10 11 12, .write 10 (.and 11 12)),
   (.rop .or 10 11 12, .write 10 (.or 11 12)),
   (.rop .mul 10 11 12, .write 10 (.mul 11 12)),
   (.rop .div 10 11 12, .write 10 (.div 11 12)),
   (.rop .rem 10 11 12, .write 10 (.rem 11 12)),
   (.rop .divu 10 11 12, .write 10 (.divu 11 12)),
   (.rop .mulhu 10 11 12, .write 10 (.mulhu 11 12)),
   (.rop .remu 10 11 12, .write 10 (.remu 11 12))]

example : ruleTable.all (fun p => decide (p.1.effect = p.2)) = true := by decide

/-- No instruction of RV32IM that writes a register is outside the table. -/
example : (anyWord ++ ruleTable.map (·.1)).all (fun i => decide (i.effect ≠ .reject)) = true := by
  decide

/-! ## Part 2: the types -/

/-- The entry type with `a5 = c` (a constant). -/
def withA5 (c : Int) : Ty := T0.setReg a5 (.lit c)

-- U136: a variable shift of one cannot lose the only set bit.
example : (Form.sll 15 10).tyx (withA5 1) 30 =
    (v30, .le (.lit 1) v30 :: wordFacts 30) := by decide +kernel
example : (Form.sll 15 10).tyx (withA5 2) 30 =
    (v30, .or (.not (.eq (.lit 2) (.lit 1))) (.le (.lit 1) v30) :: wordFacts 30) := by decide +kernel

example : (Form.divu 15 10).tyx (T0.setReg a5 ((IExpr.lit (-1)).add x)) 30 =
    (v30, predDivFact 30 x :: wordFacts 30) := by decide +kernel
example : (Form.divu 15 10).tyx (T0.setReg a5 ((IExpr.lit 1).add x)) 30 =
    (v30, wordFacts 30) := by decide +kernel
-- At divisor zero the fact permits the architectural all-ones result.
example : (predDivFact 30 (.lit 0)).eval (fun _ => 0xffffffff) = true := by decide +kernel
example : (predDivFact 30 (.lit 1)).eval (fun _ => 1) = false := by decide +kernel

/-- The facts `0 ≤ v < n`. -/
def below (v : IExpr) (n : Int) : List Constr := [.le (.lit 0) v, .lt v (.lit n)]

-- `lui`, `sub`, `xori -1`, `sll` and `mul` by a constant: exact linear forms, no facts
example : (Form.const 0x12345000#32).tyx T0 30 = (.lit 0x12345000, []) := by decide +kernel
example : (Form.sub 10 11).tyx T0 30 = (x.sub y, []) := by decide +kernel
example : (Form.xori 10 (-1#12)).tyx T0 30 = ((IExpr.lit (-1)).sub x, []) := by decide +kernel
example : (Form.sll 10 15).tyx (withA5 3) 30 = (x.smul 8, []) := by decide +kernel
-- the shift amount is taken mod 32: 35 is 3
example : (Form.sll 10 15).tyx (withA5 35) 30 = (x.smul 8, []) := by decide +kernel
example : (Form.mul 10 15).tyx (withA5 20) 30 = (x.smul 20, []) := by decide +kernel
example : (Form.mul 15 10).tyx (withA5 20) 30 = (x.smul 20, []) := by decide +kernel
-- a negative constant (a word 2^32 - 3 is -3 as an `li` gives it): the form is exact modulo 2^32
example : (Form.mul 10 15).tyx (withA5 (-3)) 30 = (x.smul (-3), []) := by decide +kernel

-- Literal types are interpreted as RV32 words before evaluating the instruction.
example : (Form.srli 15 31#5).tyx (withA5 (-1)) 30 = (.lit 1, []) := by decide +kernel
example : (Form.slli 15 31#5).tyx (withA5 3) 30 = (.lit 0x80000000, []) := by decide +kernel
example : (Form.sltiu 15 (-1#12)).tyx (withA5 (-2)) 30 = (.lit 1, []) := by decide +kernel
example : (Form.sltiu 15 (-1#12)).tyx (withA5 (-1)) 30 = (.lit 0, []) := by decide +kernel
example : (Form.slti 15 (-1#12)).tyx (withA5 0x1fffffffe) 30 = (.lit 1, []) := by decide +kernel
example : (Form.slti 15 (-1#12)).tyx (withA5 (-1)) 30 = (.lit 0, []) := by decide +kernel
example : (Form.slt 15 0).tyx (withA5 0x80000000) 30 = (.lit 1, []) := by decide +kernel
example : (Form.sltu 15 0).tyx (withA5 0x80000000) 30 = (.lit 0, []) := by decide +kernel
example : (Form.srai 15 31#5).tyx (withA5 0x80000000) 30 = (.lit 0xffffffff, []) := by
  decide +kernel
example : (Form.ori 15 (-16#12)).tyx (withA5 3) 30 = (.lit 0xfffffff3, []) := by decide +kernel
example : (Form.div 15 0).tyx (withA5 26) 30 = (.lit 0xffffffff, []) := by decide +kernel
example : (Form.rem 15 0).tyx (withA5 (-1)) 30 = (.lit 0xffffffff, []) := by decide +kernel
example : (Form.div 15 10).tyx (withA5 26) 30 = (v30, wordFacts 30) := by decide +kernel
example : (Form.divu 15 0).tyx (withA5 26) 30 = (.lit 0xffffffff, []) := by decide +kernel
example : (Form.remu 15 0).tyx (withA5 26) 30 = (.lit 26, []) := by decide +kernel
example : (Form.divu 15 15).tyx (withA5 26) 30 = (.lit 1, []) := by decide +kernel
example : (Form.remu 15 15).tyx (withA5 26) 30 = (.lit 0, []) := by decide +kernel
example : (Form.mulhu 15 15).tyx (withA5 (-1)) 30 = (.lit 0xfffffffe, []) := by decide +kernel
example : (Form.slt 15 10).tyx (withA5 (-1)) 30 = (v30, boolFacts 30) := by decide +kernel
example : (Form.sltu 15 10).tyx (withA5 255) 30 = (v30, sltu255Fact 30 x :: boolFacts 30) := by
  decide +kernel
example : (Form.mulhu 15 10).tyx (withA5 (-1)) 30 = (v30, wordFacts 30) := by decide +kernel
example : (Form.andi 15 (-16#12)).tyx (withA5 (-1)) 30 = (.lit 0xfffffff0, []) := by decide +kernel
example : (Form.and 15 10).tyx ((withA5 (-2)).setReg 10 (.lit 3)) 30 = (.lit 2, []) := by
  decide +kernel

example : (Form.or 15 10).tyx ((withA5 (-2)).setReg 10 (.lit 3)) 30 = (.lit 0xffffffff, []) := by
  decide +kernel
example : (Form.or 15 10).tyx (withA5 (-2)) 30 = (v30, wordFacts 30) := by decide +kernel

-- no constant operand: an unknown word
example : (Form.sll 10 11).tyx T0 30 =
    (v30, .or (.not (.eq x (.lit 1))) (.le (.lit 1) v30) :: wordFacts 30) := by decide +kernel
example : (Form.mul 10 11).tyx T0 30 = (v30, wordFacts 30) := by decide +kernel
-- `xori` by anything but -1
example : (Form.xori 10 5#12).tyx T0 30 = (v30, wordFacts 30) := by decide +kernel

-- `and` with a mask of the low bits: `a mod 2^k`
example : (Form.and 10 15).tyx (withA5 255) 30 =
    (v30, [.le (.lit 0) v30, .lt v30 (.lit 256), .dvd 256 (x.sub v30)]) := by decide +kernel
example : (Form.and 15 10).tyx (withA5 255) 30 =
    (v30, [.le (.lit 0) v30, .lt v30 (.lit 256), .dvd 256 (x.sub v30)]) := by decide +kernel
example : (Form.andi 10 7#12).tyx T0 30 =
    (v30, [.le (.lit 0) v30, .lt v30 (.lit 8), .dvd 8 (x.sub v30)]) := by decide +kernel
-- ... with the mask of the high bits: `a - (a mod 2^k)`
example : (Form.andi 10 (-8#12)).tyx T0 30 =
    (x.sub v30, [.le (.lit 0) v30, .lt v30 (.lit 8), .dvd 8 (x.sub v30)]) := by decide +kernel
example : (Form.and 10 15).tyx (withA5 4294967288) 30 =
    (x.sub v30, [.le (.lit 0) v30, .lt v30 (.lit 8), .dvd 8 (x.sub v30)]) := by decide +kernel
-- ... with any other constant: at most the constant
example : (Form.and 10 15).tyx (withA5 100) 30 = (v30, [.le (.lit 0) v30, .le v30 (.lit 100)]) := by
  decide +kernel
-- ... with no constant: an unknown word
example : (Form.and 10 11).tyx T0 30 = (v30, wordFacts 30) := by decide +kernel

-- The window must describe this operand pair in this order.
def byteShift : Ty := { T0 with facts := [srlByteFact x y] }
example : (Form.srl 10 11).tyx byteShift 30 = (v30, below v30 256) := by decide +kernel
example : (Form.srl 11 10).tyx byteShift 30 = (v30, wordFacts 30) := by decide +kernel
example : (Form.sltu 15 10).tyx (withA5 255) 30 =
    (v30, sltu255Fact 30 x :: boolFacts 30) := by decide +kernel
example : (Form.sltu 15 10).tyx (withA5 254) 30 = (v30, boolFacts 30) := by decide +kernel

-- `srli` and `srl`: below 2^(32 - amount)
example : (Form.srli 10 4#5).tyx T0 30 = (v30, below v30 (2 ^ 28)) := by decide +kernel
example : (Form.srli 10 31#5).tyx T0 30 = (v30, below v30 2) := by decide +kernel
example : (Form.srl 10 15).tyx (withA5 36) 30 = (v30, below v30 (2 ^ 28)) := by decide +kernel
example : (Form.srl 10 11).tyx T0 30 = (v30, wordFacts 30) := by decide +kernel

-- `remu` by a power of two: `a mod 2^k`; by another constant c: below c; by 0 or by a variable: a word
example : (Form.remu 10 15).tyx (withA5 16) 30 =
    (v30, [.le (.lit 0) v30, .lt v30 (.lit 16), .dvd 16 (x.sub v30)]) := by decide +kernel
example : (Form.remu 10 15).tyx (withA5 10) 30 = (v30, [.le (.lit 0) v30, .le v30 (.lit 9)]) := by
  decide +kernel
example : (Form.remu 10 15).tyx (withA5 0) 30 = (v30, wordFacts 30) := by decide +kernel
example : (Form.remu 10 11).tyx T0 30 = (v30, wordFacts 30) := by decide +kernel

-- the comparisons: 0 or 1; every other result: an unknown word
example : (Form.slt 10 11).tyx T0 30 = (v30, [.le (.lit 0) v30, .le v30 (.lit 1)]) := by
  decide +kernel
example : Form.any.tyx T0 30 = (v30, wordFacts 30) := by decide +kernel

/-! ## Part 3: functions -/

def base : Word := 0x42000000

/-- The signature of a function of `a0 = x`, `a1 = y` that gives `a0` the type `out` and the exit
    constraint `post` (the variable `r` is the existential one when `vars = [20]`). -/
def sigOf (out : IExpr) (post : Constr) (vars : List Var) : Sig :=
  { params := [0, 1], inRegs := [(a0, x), (a1, y)], outVars := vars, outRegs := [(a0, out)], post := post }

/-- The record of straight-line code: from the entry type, `Fn.writeTy` of the effect of each
    instruction, at the parcel index where it starts; the last point (the `ret`) gets the last type. -/
def walk (f0 : Fn) (c : Code) : Nat → Nat → Ty → List (Nat × Ty)
  | 0, k, S => [(k, S)]
  | fuel + 1, k, S =>
    match c.fetch (f0.pcOf k) with
    | some d =>
      match d.instr.effect with
      | .write rd form => (k, S) :: walk f0 c fuel (k + d.len / 2) (f0.writeTy S rd form)
      | _ => [(k, S)]
    | none => [(k, S)]

def mk (c : Code) (n : Nat) (sg : Sig) : Fn :=
  let f0 : Fn :=
    { sig := sg, entry := base, size := n, regVar := keptVars, types := [], fresh := 30 }
  { f0 with types := walk f0 c n 0 f0.initTy }

/-! ### Constant folding through decoded instructions -/

-- li a0, -1; srli a0, a0, 31; slli a0, a0, 31; sltiu a1, a0, -1;
-- andi a1, a1, 1; and a1, a1, a1; or a0, a0, a1; ret
def foldedCode : Code := Code.single base
  #[0x0513, 0xfff0, 0x5513, 0x01f5, 0x1513, 0x01f5, 0x3593, 0xfff5,
    0xf593, 0x0015, 0xf5b3, 0x00b5, 0x6533, 0x00b5, 0x8082]

def foldedSig : Sig := sigOf (.lit 0x80000001) Constr.tt []
def folded : Fn := mk foldedCode 15 foldedSig

theorem folded_check : folded.check foldedCode = true := by decide +kernel

theorem folded_meets (T : TokEnv) : Meets foldedCode [(base, 30)] base T foldedSig :=
  folded.check_sound foldedCode T folded_check rfl

example : (mk foldedCode 15 (sigOf (.lit 0x80000000) Constr.tt [])).check foldedCode = false := by
  decide +kernel

-- ori a0, x0, -16; srai a1, a0, 4; mulhu a0, a1, a1; sltu a2, a0, a1;
-- slt a3, a0, a2; slti a4, a0, -1; add a0, a2, a3; add a0, a0, a4; ret
def foldedHighCode : Code := Code.single base
  #[0x6513, 0xff00, 0x5593, 0x4045, 0xb533, 0x02b5, 0x3633, 0x00b5,
    0x26b3, 0x00c5, 0x2713, 0xfff5, 0x0533, 0x00d6, 0x0533, 0x00e5, 0x8082]

def foldedHighSig : Sig := sigOf (.lit 3) Constr.tt []
def foldedHigh : Fn := mk foldedHighCode 17 foldedHighSig

theorem foldedHigh_check : foldedHigh.check foldedHighCode = true := by decide +kernel
theorem foldedHigh_meets (T : TokEnv) : Meets foldedHighCode [(base, 34)] base T foldedHighSig :=
  foldedHigh.check_sound foldedHighCode T foldedHigh_check rfl

example : (mk foldedHighCode 17 (sigOf (.lit 2) Constr.tt [])).check foldedHighCode = false := by
  decide +kernel

/-! ### lui_const: lui a0, 0x12345; addi a0, a0, 0x678; ret -/

def lui_constCode : Code := Code.single base #[0x5537, 0x1234, 0x0513, 0x6785, 0x8082]
def lui_const : Fn := mk lui_constCode 5 (sigOf (IExpr.lit (305419896)) Constr.tt [])
theorem lui_const_check : lui_const.check lui_constCode = true := by decide +kernel
theorem lui_const_meets (T : TokEnv) : Meets lui_constCode [(base, 10)] base T (sigOf (IExpr.lit (305419896)) Constr.tt []) :=
  lui_const.check_sound lui_constCode T lui_const_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 4), after every other instruction. -/
def lui_constBad : Fn := mk lui_constCode 5 (sigOf (IExpr.lit (305419897)) Constr.tt [])
theorem lui_const_bad : lui_constBad.check lui_constCode = false := by decide +kernel
example : lui_constBad.structOk = true := by decide +kernel
example : lui_constBad.instr lui_constCode 4 = false := by decide +kernel
example : (List.range 4).all (lui_constBad.instr lui_constCode) = true := by decide +kernel

/-! ### sub_neg: sub a0, a1, a0; ret -/

def sub_negCode : Code := Code.single base #[0x8533, 0x40a5, 0x8082]
def sub_neg : Fn := mk sub_negCode 3 (sigOf (y.sub x) Constr.tt [])
theorem sub_neg_check : sub_neg.check sub_negCode = true := by decide +kernel
theorem sub_neg_meets (T : TokEnv) : Meets sub_negCode [(base, 6)] base T (sigOf (y.sub x) Constr.tt []) :=
  sub_neg.check_sound sub_negCode T sub_neg_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def sub_negBad : Fn := mk sub_negCode 3 (sigOf (x.sub y) Constr.tt [])
theorem sub_neg_bad : sub_negBad.check sub_negCode = false := by decide +kernel
example : sub_negBad.structOk = true := by decide +kernel
example : sub_negBad.instr sub_negCode 2 = false := by decide +kernel
example : (List.range 2).all (sub_negBad.instr sub_negCode) = true := by decide +kernel

/-! ### neg: neg a0, a0; ret -/

def negCode : Code := Code.single base #[0x0533, 0x40a0, 0x8082]
def neg : Fn := mk negCode 3 (sigOf ((IExpr.lit (0)).sub x) Constr.tt [])
theorem neg_check : neg.check negCode = true := by decide +kernel
theorem neg_meets (T : TokEnv) : Meets negCode [(base, 6)] base T (sigOf ((IExpr.lit (0)).sub x) Constr.tt []) :=
  neg.check_sound negCode T neg_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def negBad : Fn := mk negCode 3 (sigOf x Constr.tt [])
theorem neg_bad : negBad.check negCode = false := by decide +kernel
example : negBad.structOk = true := by decide +kernel
example : negBad.instr negCode 2 = false := by decide +kernel
example : (List.range 2).all (negBad.instr negCode) = true := by decide +kernel

/-! ### not_: not a0, a0; ret -/

def not_Code : Code := Code.single base #[0x4513, 0xfff5, 0x8082]
def not_ : Fn := mk not_Code 3 (sigOf ((IExpr.lit (-1)).sub x) Constr.tt [])
theorem not__check : not_.check not_Code = true := by decide +kernel
theorem not__meets (T : TokEnv) : Meets not_Code [(base, 6)] base T (sigOf ((IExpr.lit (-1)).sub x) Constr.tt []) :=
  not_.check_sound not_Code T not__check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def not_Bad : Fn := mk not_Code 3 (sigOf ((IExpr.lit (0)).sub x) Constr.tt [])
theorem not__bad : not_Bad.check not_Code = false := by decide +kernel
example : not_Bad.structOk = true := by decide +kernel
example : not_Bad.instr not_Code 2 = false := by decide +kernel
example : (List.range 2).all (not_Bad.instr not_Code) = true := by decide +kernel

/-! ### andi_low: andi a0, a0, 7; ret -/

def andi_lowCode : Code := Code.single base #[0x891d, 0x8082]
def andi_low : Fn := mk andi_lowCode 2 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (7))) (Constr.and (Constr.dvd 8 (x.sub r)) Constr.tt))) [20])
theorem andi_low_check : andi_low.check andi_lowCode = true := by decide +kernel
theorem andi_low_meets (T : TokEnv) : Meets andi_lowCode [(base, 4)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (7))) (Constr.and (Constr.dvd 8 (x.sub r)) Constr.tt))) [20]) :=
  andi_low.check_sound andi_lowCode T andi_low_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 1), after every other instruction. -/
def andi_lowBad : Fn := mk andi_lowCode 2 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (6))) (Constr.and (Constr.dvd 8 (x.sub r)) Constr.tt))) [20])
theorem andi_low_bad : andi_lowBad.check andi_lowCode = false := by decide +kernel
example : andi_lowBad.structOk = true := by decide +kernel
example : andi_lowBad.instr andi_lowCode 1 = false := by decide +kernel
example : (List.range 1).all (andi_lowBad.instr andi_lowCode) = true := by decide +kernel

/-! ### andi_high: andi a0, a0, -8; ret -/

def andi_highCode : Code := Code.single base #[0x9961, 0x8082]
def andi_high : Fn := mk andi_highCode 2 (sigOf r (Constr.and (Constr.dvd 8 r) (Constr.and (Constr.le r x) (Constr.and (Constr.lt x (r.add (IExpr.lit (8)))) Constr.tt))) [20])
theorem andi_high_check : andi_high.check andi_highCode = true := by decide +kernel
theorem andi_high_meets (T : TokEnv) : Meets andi_highCode [(base, 4)] base T (sigOf r (Constr.and (Constr.dvd 8 r) (Constr.and (Constr.le r x) (Constr.and (Constr.lt x (r.add (IExpr.lit (8)))) Constr.tt))) [20]) :=
  andi_high.check_sound andi_highCode T andi_high_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 1), after every other instruction. -/
def andi_highBad : Fn := mk andi_highCode 2 (sigOf r (Constr.and (Constr.dvd 8 r) (Constr.and (Constr.le r x) (Constr.and (Constr.lt x (r.add (IExpr.lit (7)))) Constr.tt))) [20])
theorem andi_high_bad : andi_highBad.check andi_highCode = false := by decide +kernel
example : andi_highBad.structOk = true := by decide +kernel
example : andi_highBad.instr andi_highCode 1 = false := by decide +kernel
example : (List.range 1).all (andi_highBad.instr andi_highCode) = true := by decide +kernel

/-! ### and_ff: li a5, 255; and a0, a0, a5; ret -/

def and_ffCode : Code := Code.single base #[0x0793, 0x0ff0, 0x8d7d, 0x8082]
def and_ff : Fn := mk and_ffCode 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (256))) (Constr.and (Constr.dvd 256 (x.sub r)) Constr.tt))) [20])
theorem and_ff_check : and_ff.check and_ffCode = true := by decide +kernel
theorem and_ff_meets (T : TokEnv) : Meets and_ffCode [(base, 8)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (256))) (Constr.and (Constr.dvd 256 (x.sub r)) Constr.tt))) [20]) :=
  and_ff.check_sound and_ffCode T and_ff_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 3), after every other instruction. -/
def and_ffBad : Fn := mk and_ffCode 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (255))) (Constr.and (Constr.dvd 256 (x.sub r)) Constr.tt))) [20])
theorem and_ff_bad : and_ffBad.check and_ffCode = false := by decide +kernel
example : and_ffBad.structOk = true := by decide +kernel
example : and_ffBad.instr and_ffCode 3 = false := by decide +kernel
example : (List.range 3).all (and_ffBad.instr and_ffCode) = true := by decide +kernel

/-! ### cmp: slt a0, a0, a1; ret -/

def cmpCode : Code := Code.single base #[0x2533, 0x00b5, 0x8082]
def cmp : Fn := mk cmpCode 3 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20])
theorem cmp_check : cmp.check cmpCode = true := by decide +kernel
theorem cmp_meets (T : TokEnv) : Meets cmpCode [(base, 6)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20]) :=
  cmp.check_sound cmpCode T cmp_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def cmpBad : Fn := mk cmpCode 3 (sigOf r (Constr.eq r (IExpr.lit 0)) [20])
theorem cmp_bad : cmpBad.check cmpCode = false := by decide +kernel
example : cmpBad.structOk = true := by decide +kernel
example : cmpBad.instr cmpCode 2 = false := by decide +kernel
example : (List.range 2).all (cmpBad.instr cmpCode) = true := by decide +kernel

/-! ### cmpu: sltu a0, a0, a1; ret -/

def cmpuCode : Code := Code.single base #[0x3533, 0x00b5, 0x8082]
def cmpu : Fn := mk cmpuCode 3 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20])
theorem cmpu_check : cmpu.check cmpuCode = true := by decide +kernel
theorem cmpu_meets (T : TokEnv) : Meets cmpuCode [(base, 6)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20]) :=
  cmpu.check_sound cmpuCode T cmpu_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def cmpuBad : Fn := mk cmpuCode 3 (sigOf r (Constr.eq r (IExpr.lit 1)) [20])
theorem cmpu_bad : cmpuBad.check cmpuCode = false := by decide +kernel
example : cmpuBad.structOk = true := by decide +kernel
example : cmpuBad.instr cmpuCode 2 = false := by decide +kernel
example : (List.range 2).all (cmpuBad.instr cmpuCode) = true := by decide +kernel

/-! ### slti_: slti a0, a0, 5; ret -/

def slti_Code : Code := Code.single base #[0x2513, 0x0055, 0x8082]
def slti_ : Fn := mk slti_Code 3 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20])
theorem slti__check : slti_.check slti_Code = true := by decide +kernel
theorem slti__meets (T : TokEnv) : Meets slti_Code [(base, 6)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (1))) Constr.tt)) [20]) :=
  slti_.check_sound slti_Code T slti__check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 2), after every other instruction. -/
def slti_Bad : Fn := mk slti_Code 3 (sigOf r (Constr.eq r (IExpr.lit 1)) [20])
theorem slti__bad : slti_Bad.check slti_Code = false := by decide +kernel
example : slti_Bad.structOk = true := by decide +kernel
example : slti_Bad.instr slti_Code 2 = false := by decide +kernel
example : (List.range 2).all (slti_Bad.instr slti_Code) = true := by decide +kernel

/-! ### srli_: srli a0, a0, 4; ret -/

def srli_Code : Code := Code.single base #[0x8111, 0x8082]
def srli_ : Fn := mk srli_Code 2 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (268435456))) Constr.tt)) [20])
theorem srli__check : srli_.check srli_Code = true := by decide +kernel
theorem srli__meets (T : TokEnv) : Meets srli_Code [(base, 4)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (268435456))) Constr.tt)) [20]) :=
  srli_.check_sound srli_Code T srli__check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 1), after every other instruction. -/
def srli_Bad : Fn := mk srli_Code 2 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (134217728))) Constr.tt)) [20])
theorem srli__bad : srli_Bad.check srli_Code = false := by decide +kernel
example : srli_Bad.structOk = true := by decide +kernel
example : srli_Bad.instr srli_Code 1 = false := by decide +kernel
example : (List.range 1).all (srli_Bad.instr srli_Code) = true := by decide +kernel

/-! ### srl_c: li a5, 36; srl a0, a0, a5; ret (the amount is taken mod 32, so it is 4) -/

def srl_cCode : Code := Code.single base #[0x0793, 0x0240, 0x5533, 0x00f5, 0x8082]
def srl_c : Fn := mk srl_cCode 5 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (268435456))) Constr.tt)) [20])
theorem srl_c_check : srl_c.check srl_cCode = true := by decide +kernel
theorem srl_c_meets (T : TokEnv) : Meets srl_cCode [(base, 10)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (268435456))) Constr.tt)) [20]) :=
  srl_c.check_sound srl_cCode T srl_c_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 4), after every other instruction. -/
def srl_cBad : Fn := mk srl_cCode 5 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.lt r (IExpr.lit (134217728))) Constr.tt)) [20])
theorem srl_c_bad : srl_cBad.check srl_cCode = false := by decide +kernel
example : srl_cBad.structOk = true := by decide +kernel
example : srl_cBad.instr srl_cCode 4 = false := by decide +kernel
example : (List.range 4).all (srl_cBad.instr srl_cCode) = true := by decide +kernel

/-! ### sll_c: li a5, 3; sll a0, a0, a5; ret -/

def sll_cCode : Code := Code.single base #[0x478d, 0x1533, 0x00f5, 0x8082]
def sll_c : Fn := mk sll_cCode 4 (sigOf (x.smul 8) Constr.tt [])
theorem sll_c_check : sll_c.check sll_cCode = true := by decide +kernel
theorem sll_c_meets (T : TokEnv) : Meets sll_cCode [(base, 8)] base T (sigOf (x.smul 8) Constr.tt []) :=
  sll_c.check_sound sll_cCode T sll_c_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 3), after every other instruction. -/
def sll_cBad : Fn := mk sll_cCode 4 (sigOf (x.smul 7) Constr.tt [])
theorem sll_c_bad : sll_cBad.check sll_cCode = false := by decide +kernel
example : sll_cBad.structOk = true := by decide +kernel
example : sll_cBad.instr sll_cCode 3 = false := by decide +kernel
example : (List.range 3).all (sll_cBad.instr sll_cCode) = true := by decide +kernel

/-! ### mul_c: li a5, 20; mul a0, a0, a5; ret -/

def mul_cCode : Code := Code.single base #[0x47d1, 0x0533, 0x02f5, 0x8082]
def mul_c : Fn := mk mul_cCode 4 (sigOf (x.smul 20) Constr.tt [])
theorem mul_c_check : mul_c.check mul_cCode = true := by decide +kernel
theorem mul_c_meets (T : TokEnv) : Meets mul_cCode [(base, 8)] base T (sigOf (x.smul 20) Constr.tt []) :=
  mul_c.check_sound mul_cCode T mul_c_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 3), after every other instruction. -/
def mul_cBad : Fn := mk mul_cCode 4 (sigOf (x.smul 21) Constr.tt [])
theorem mul_c_bad : mul_cBad.check mul_cCode = false := by decide +kernel
example : mul_cBad.structOk = true := by decide +kernel
example : mul_cBad.instr mul_cCode 3 = false := by decide +kernel
example : (List.range 3).all (mul_cBad.instr mul_cCode) = true := by decide +kernel

/-! ### remu_p2: li a5, 16; remu a0, a0, a5; ret -/

def remu_p2Code : Code := Code.single base #[0x47c1, 0x7533, 0x02f5, 0x8082]
def remu_p2 : Fn := mk remu_p2Code 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (15))) (Constr.and (Constr.dvd 16 (x.sub r)) Constr.tt))) [20])
theorem remu_p2_check : remu_p2.check remu_p2Code = true := by decide +kernel
theorem remu_p2_meets (T : TokEnv) : Meets remu_p2Code [(base, 8)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (15))) (Constr.and (Constr.dvd 16 (x.sub r)) Constr.tt))) [20]) :=
  remu_p2.check_sound remu_p2Code T remu_p2_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 3), after every other instruction. -/
def remu_p2Bad : Fn := mk remu_p2Code 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (14))) (Constr.and (Constr.dvd 16 (x.sub r)) Constr.tt))) [20])
theorem remu_p2_bad : remu_p2Bad.check remu_p2Code = false := by decide +kernel
example : remu_p2Bad.structOk = true := by decide +kernel
example : remu_p2Bad.instr remu_p2Code 3 = false := by decide +kernel
example : (List.range 3).all (remu_p2Bad.instr remu_p2Code) = true := by decide +kernel

/-! ### remu_c: li a5, 10; remu a0, a0, a5; ret -/

def remu_cCode : Code := Code.single base #[0x47a9, 0x7533, 0x02f5, 0x8082]
def remu_c : Fn := mk remu_cCode 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (9))) Constr.tt)) [20])
theorem remu_c_check : remu_c.check remu_cCode = true := by decide +kernel
theorem remu_c_meets (T : TokEnv) : Meets remu_cCode [(base, 8)] base T (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (9))) Constr.tt)) [20]) :=
  remu_c.check_sound remu_cCode T remu_c_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 3), after every other instruction. -/
def remu_cBad : Fn := mk remu_cCode 4 (sigOf r (Constr.and (Constr.le (IExpr.lit (0)) r) (Constr.and (Constr.le r (IExpr.lit (8))) Constr.tt)) [20])
theorem remu_c_bad : remu_cBad.check remu_cCode = false := by decide +kernel
example : remu_cBad.structOk = true := by decide +kernel
example : remu_cBad.instr remu_cCode 3 = false := by decide +kernel
example : (List.range 3).all (remu_cBad.instr remu_cCode) = true := by decide +kernel

/-! ### misc: or, xor, ori, srai, sra, div, rem, mulhu, mulhsu, divu, remu, and, xori 7, sll, srl, mul of a0 and a1 (every result an unknown word), mv a0, a2; ret -/

def miscCode : Code := Code.single base #[0x6633, 0x00b5, 0x46b3, 0x00b5, 0x6713, 0x0055, 0x5793, 0x4035, 0x5833, 0x40b5, 0x48b3, 0x02b5, 0x6633, 0x02b5, 0x36b3, 0x02b5, 0x2733, 0x02b5, 0x57b3, 0x02b5, 0x7833, 0x02b5, 0x78b3, 0x00b5, 0x4613, 0x0075, 0x16b3, 0x00b5, 0x5733, 0x00b5, 0x07b3, 0x02b5, 0x8532, 0x8082]
def misc : Fn := mk miscCode 34 (sigOf r Constr.tt [20])
theorem misc_check : misc.check miscCode = true := by decide +kernel
theorem misc_meets (T : TokEnv) : Meets miscCode [(base, 68)] base T (sigOf r Constr.tt [20]) :=
  misc.check_sound miscCode T misc_check rfl

/-- A claim the rule does not give: refused at the `ret` (parcel 33), after every other instruction. -/
def miscBad : Fn := mk miscCode 34 (sigOf x Constr.tt [])
theorem misc_bad : miscBad.check miscCode = false := by decide +kernel
example : miscBad.structOk = true := by decide +kernel
example : miscBad.instr miscCode 33 = false := by decide +kernel
example : (List.range 33).all (miscBad.instr miscCode) = true := by decide +kernel


/-- info: 'TypedTests.RV32Arith.lui_const_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lui_const_meets

/-- info: 'TypedTests.RV32Arith.andi_high_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms andi_high_meets

/-- info: 'TypedTests.RV32Arith.folded_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms folded_meets

end TypedTests.RV32Arith
