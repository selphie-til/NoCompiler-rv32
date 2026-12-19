import NoCompiler.RV32.Compressed

/-
Prints what the RV32 decoders make of each word on stdin, for check-decode.py.
A line `c N` is a 16-bit parcel, `w N` a 32-bit word. The answer to a parcel is
`C-form|expansion`, to a word the instruction; `-` where the decoder gives none.
Assembly syntax is LLVM's with numeric registers.
-/
open NoCompiler.RV32

def x (r : Reg) : String := s!"x{r.val}"
def s {n : Nat} (v : BitVec n) : String := toString v.toInt
def u {n : Nat} (v : BitVec n) : String := toString v.toNat

def asm : Instr → String
  | .lui rd i => s!"lui {x rd}, {u i}"
  | .auipc rd i => s!"auipc {x rd}, {u i}"
  | .jal rd o => s!"jal {x rd}, {s o}"
  | .jalr rd rs o => s!"jalr {x rd}, {s o}({x rs})"
  | .branch op a b o =>
    let m := match op with
      | .beq => "beq" | .bne => "bne" | .blt => "blt" | .bge => "bge"
      | .bltu => "bltu" | .bgeu => "bgeu"
    s!"{m} {x a}, {x b}, {s o}"
  | .load op rd rs o =>
    let m := match op with | .lb => "lb" | .lh => "lh" | .lw => "lw" | .lbu => "lbu" | .lhu => "lhu"
    s!"{m} {x rd}, {s o}({x rs})"
  | .store op rs rs2 o =>
    let m := match op with | .sb => "sb" | .sh => "sh" | .sw => "sw"
    s!"{m} {x rs2}, {s o}({x rs})"
  | .iop op rd rs i =>
    let m := match op with
      | .addi => "addi" | .slti => "slti" | .sltiu => "sltiu" | .xori => "xori"
      | .ori => "ori" | .andi => "andi"
    s!"{m} {x rd}, {x rs}, {s i}"
  | .shift op rd rs sh =>
    let m := match op with | .slli => "slli" | .srli => "srli" | .srai => "srai"
    s!"{m} {x rd}, {x rs}, {u sh}"
  | .rop op rd a b =>
    let m := match op with
      | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt" | .sltu => "sltu"
      | .xor => "xor" | .srl => "srl" | .sra => "sra" | .or => "or" | .and => "and"
      | .mul => "mul" | .mulh => "mulh" | .mulhsu => "mulhsu" | .mulhu => "mulhu"
      | .div => "div" | .divu => "divu" | .rem => "rem" | .remu => "remu"
    s!"{m} {x rd}, {x a}, {x b}"
  -- the CSR as a number: check-decode.py turns llvm-mc's CSR names into numbers
  | .csr op rd src c =>
    let m := match op with | .rw => "csrrw" | .rs => "csrrs" | .rc => "csrrc"
    match src with
    | .reg r => s!"{m} {x rd}, {u c}, {x r}"
    | .imm i => s!"{m}i {x rd}, {u c}, {u i}"

def casm : CInstr → String
  | .addi4spn rd i => s!"c.addi4spn {x rd}, x2, {u i}"
  | .lw rd rs i => s!"c.lw {x rd}, {u i}({x rs})"
  | .sw rs rs2 i => s!"c.sw {x rs2}, {u i}({x rs})"
  | .addi rd i =>
    if rd = 0 then (if i = 0 then "c.nop" else s!"c.nop {s i}") else s!"c.addi {x rd}, {s i}"
  | .jal o => s!"c.jal {s o}"
  | .li rd i => s!"c.li {x rd}, {s i}"
  | .addi16sp i => s!"c.addi16sp x2, {s i}"
  | .lui rd i => s!"c.lui {x rd}, {u (i.signExtend 20)}"
  | .srli rd sh => s!"c.srli {x rd}, {u sh}"
  | .srai rd sh => s!"c.srai {x rd}, {u sh}"
  | .andi rd i => s!"c.andi {x rd}, {s i}"
  | .sub rd r => s!"c.sub {x rd}, {x r}"
  | .xor rd r => s!"c.xor {x rd}, {x r}"
  | .or rd r => s!"c.or {x rd}, {x r}"
  | .and rd r => s!"c.and {x rd}, {x r}"
  | .j o => s!"c.j {s o}"
  | .beqz r o => s!"c.beqz {x r}, {s o}"
  | .bnez r o => s!"c.bnez {x r}, {s o}"
  | .slli rd sh => s!"c.slli {x rd}, {u sh}"
  | .lwsp rd i => s!"c.lwsp {x rd}, {u i}(x2)"
  | .jr r => s!"c.jr {x r}"
  | .mv rd r => s!"c.mv {x rd}, {x r}"
  | .jalr r => s!"c.jalr {x r}"
  | .add rd r => s!"c.add {x rd}, {x r}"
  | .swsp r i => s!"c.swsp {x r}, {u i}(x2)"

def main : IO Unit := do
  let out ← IO.getStdout
  let stdin ← IO.getStdin
  repeat
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty then break
    match line.splitOn " " with
    | ["c", n] =>
      let h : Half := BitVec.ofNat 16 n.toNat!
      match decodeC h with
      | some c =>
        -- the expansion must be what `decodeAt` hands to `exec`, with length 2
        if decodeAt h none ≠ some ⟨c.expand, 2⟩ then out.putStrLn "decodeAt-mismatch"
        else out.putStrLn s!"{casm c}|{asm c.expand}"
      | none => out.putStrLn "-"
    | ["w", n] =>
      let w : BitVec 32 := BitVec.ofNat 32 n.toNat!
      match decodeAt (w.setWidth 16) (some ((w >>> 16).setWidth 16)) with
      | some d => out.putStrLn (if d.len = 4 then asm d.instr else "length-mismatch")
      | none => out.putStrLn "-"
    | _ => throw (IO.userError s!"bad line: {line}")
