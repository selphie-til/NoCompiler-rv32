import NoCompiler.RV32.Compressed

/-
Prints the Lean decoders' answers as terms, for crates/nocompiler-rv/tests/rv32_decode.rs.
Each line on stdin has one answer line on stdout, `-` where the decoder gives `none`:

  c H       decodeC on the parcel H:         `C-term | expansion-term`
  w W       decode on the 32-bit word W:     `term`
  d LO HI   decodeAt LO (some HI):           `len term`; HI = `-` is `none`

Numbers are decimal. A term is `.ctor arg ...` with registers as numbers, operation
enums as `.name`, and bit vectors as `repr` prints them (`0x010#12`). The constructor
and operation names come from the derived `Repr` instances, so nothing here names an
instruction by hand except the argument order of each constructor.
-/
open NoCompiler.RV32

def txt {α : Type} [Repr α] (a : α) : String := (repr a).pretty

/-- `NoCompiler.RV32.ROp.add` to `.add`. -/
def opn {α : Type} [Repr α] (a : α) : String := "." ++ ((txt a).splitOn ".").getLast!

def rg (r : Reg) : String := toString r.val

def tm (name : String) (args : List String) : String :=
  " ".intercalate (("." ++ name) :: args)

def tI : Instr → String
  | .lui rd i => tm "lui" [rg rd, txt i]
  | .auipc rd i => tm "auipc" [rg rd, txt i]
  | .jal rd o => tm "jal" [rg rd, txt o]
  | .jalr rd rs o => tm "jalr" [rg rd, rg rs, txt o]
  | .branch op a b o => tm "branch" [opn op, rg a, rg b, txt o]
  | .load op rd rs o => tm "load" [opn op, rg rd, rg rs, txt o]
  | .store op rs rs2 o => tm "store" [opn op, rg rs, rg rs2, txt o]
  | .iop op rd rs i => tm "iop" [opn op, rg rd, rg rs, txt i]
  | .shift op rd rs sh => tm "shift" [opn op, rg rd, rg rs, txt sh]
  | .rop op rd a b => tm "rop" [opn op, rg rd, rg a, rg b]
  | .csr op rd src c =>
    let t := match src with
      | .reg r => s!"(.reg {rg r})"
      | .imm i => s!"(.imm {txt i})"
    tm "csr" [opn op, rg rd, t, txt c]

def tC : CInstr → String
  | .addi4spn rd i => tm "addi4spn" [rg rd, txt i]
  | .lw rd rs i => tm "lw" [rg rd, rg rs, txt i]
  | .sw rs rs2 i => tm "sw" [rg rs, rg rs2, txt i]
  | .addi rd i => tm "addi" [rg rd, txt i]
  | .jal o => tm "jal" [txt o]
  | .li rd i => tm "li" [rg rd, txt i]
  | .addi16sp i => tm "addi16sp" [txt i]
  | .lui rd i => tm "lui" [rg rd, txt i]
  | .srli rd sh => tm "srli" [rg rd, txt sh]
  | .srai rd sh => tm "srai" [rg rd, txt sh]
  | .andi rd i => tm "andi" [rg rd, txt i]
  | .sub rd r => tm "sub" [rg rd, rg r]
  | .xor rd r => tm "xor" [rg rd, rg r]
  | .or rd r => tm "or" [rg rd, rg r]
  | .and rd r => tm "and" [rg rd, rg r]
  | .j o => tm "j" [txt o]
  | .beqz r o => tm "beqz" [rg r, txt o]
  | .bnez r o => tm "bnez" [rg r, txt o]
  | .slli rd sh => tm "slli" [rg rd, txt sh]
  | .lwsp rd i => tm "lwsp" [rg rd, txt i]
  | .jr r => tm "jr" [rg r]
  | .mv rd r => tm "mv" [rg rd, rg r]
  | .jalr r => tm "jalr" [rg r]
  | .add rd r => tm "add" [rg rd, rg r]
  | .swsp r i => tm "swsp" [rg r, txt i]

def main : IO Unit := do
  let out ← IO.getStdout
  let stdin ← IO.getStdin
  repeat
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty then break
    match line.splitOn " " with
    | ["c", n] =>
      match decodeC (BitVec.ofNat 16 n.toNat!) with
      | some c => out.putStrLn s!"{tC c} | {tI c.expand}"
      | none => out.putStrLn "-"
    | ["w", n] =>
      match decode (BitVec.ofNat 32 n.toNat!) with
      | some i => out.putStrLn (tI i)
      | none => out.putStrLn "-"
    | ["d", lo, hi] =>
      let hi : Option Half := if hi == "-" then none else some (BitVec.ofNat 16 hi.toNat!)
      match decodeAt (BitVec.ofNat 16 lo.toNat!) hi with
      | some d => out.putStrLn s!"{d.len} {tI d.instr}"
      | none => out.putStrLn "-"
    | _ => throw (IO.userError s!"bad line: {line}")
