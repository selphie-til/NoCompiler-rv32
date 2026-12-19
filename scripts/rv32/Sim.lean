import NoCompiler.RV32.Run

/-
Runs RV32 programs on the executable Lean semantics (`NoCompiler.RV32.run`), for
crates/nocompiler-rv/tests/rv32_semantics.rs. Not part of any proof.

One program per stdin line, all numbers in hex without a prefix:

  NAME PC FUEL TEXT_BASE TEXT_HEX DATA_BASE DATA_HEX OUT_BASE OUT_LEN

Memory holds TEXT and DATA at their bases and zero elsewhere. Every register starts at
0 (the programs set them all). The run starts at PC and goes while there is a step,
at most FUEL steps. It ends at the first instruction with no step: an ECALL or any
word outside the profile, a misaligned load or store, or the end of the fuel.

The answer is one line:

  NAME pc=PC stuck=0|1 regs=32 words of 8 hex digits mem=OUT_LEN bytes

`stuck=1` says the run ended because there was no step (not for want of fuel).
-/
open NoCompiler.RV32

def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseNat (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun acc c => (digit? c).map (acc * 16 + ·)) 0

def parseBytes (s : String) : Option ByteArray := do
  let ds ← s.toList.mapM digit?
  let rec go : List Nat → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | a :: b :: rest, acc => go rest (acc.push (UInt8.ofNat (a * 16 + b)))
  go ds ByteArray.empty

def hexDigit (n : Nat) : Char := Nat.digitChar n

def hexPad (digits n : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, n, acc => go k (n / 16) (hexDigit (n % 16) :: acc)
  String.ofList (go digits n [])

/-- Memory with `text` and `data` at their bases, zero elsewhere. -/
def mkMem (tb : Nat) (text : ByteArray) (db : Nat) (data : ByteArray) : Word → Byte :=
  fun a =>
    let n := a.toNat
    if tb ≤ n ∧ n - tb < text.size then BitVec.ofNat 8 (text.get! (n - tb)).toNat
    else if db ≤ n ∧ n - db < data.size then BitVec.ofNat 8 (data.get! (n - db)).toNat
    else 0

def runLine (line : String) : Option String := do
  let [name, pc, fuel, tb, th, db, dh, ob, ol] := line.splitOn " " | none
  let pc ← parseNat pc
  let fuel ← parseNat fuel
  let tb ← parseNat tb
  let text ← parseBytes th
  let db ← parseNat db
  let data ← parseBytes dh
  let ob ← parseNat ob
  let ol ← parseNat ol
  let s0 : State := { regs := fun _ => 0, pc := BitVec.ofNat 32 pc, mem := mkMem tb text db data }
  let s := run fuel s0
  let stuck := (step? s).isNone
  let regs := String.join ((List.range 32).map fun i => hexPad 8 (s.reg (Fin.ofNat 32 i)).toNat)
  let mem := String.join ((List.range ol).map fun i =>
    hexPad 2 (s.mem (BitVec.ofNat 32 (ob + i))).toNat)
  pure s!"{name} pc={hexPad 8 s.pc.toNat} stuck={if stuck then 1 else 0} regs={regs} mem={mem}"

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if !line.isEmpty then
    match runLine line with
    | some out => IO.println out
    | none => IO.println s!"error bad line: {line.take 60}"
  loop h

def main : IO Unit := do
  loop (← IO.getStdin)
