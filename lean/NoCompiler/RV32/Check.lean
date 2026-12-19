import NoCompiler.RV32.Interval
import NoCompiler.RV32.Sem
import NoCompiler.Typed.CheckBase

/-
The Lean checker for typed RV32 (ILP32): registers, branches, loops, loads from borrowed byte
ranges and stores to read-write ones, and a stack frame (phase4-design.md, units U3 and U4;
phase5-widening-design.md, units U7 and U8).

The record and the edge discipline are those of the RISC-V checker (NoCompiler/Typed/Check.lean) and
the AArch64 one (NoCompiler/A64/Check.lean): a type before every instruction, each instruction's rule
computes the type after it, and every edge is checked against the target's recorded type by
entailment (`STy.ent`, certificates and all) under an instantiation θ that the heuristic proposes and
`sub` re-checks. The record is a hint and is not trusted: `Fn.check_sound` (RV32/Sound/Main.lean)
proves that an accepted function meets its signature.

The data shape:

* `Ty`: the type of a point, the registers' value types (a register not listed is any word; x0 is
  always `0`), facts, and the stack slots (the 4-byte word at `sp₀ + c`, where `sp₀` is the entry
  sp, has a type; U8). No flags (RISC-V compares inside the branch) and no capabilities: the
  borrowed ranges are the signature's and never change, so what they say of the address space is a
  global fact (`Fn.globFacts`, with the entry constraint) that every entailment reads. (Unit U18a,
  docs/rv32/u18-loaded-ptr-design.md, (a1)) A borrowed range may have word fields, until forgotten: `globFacts` says where each lies, a 4-byte load at one gets the field's type (`fieldTy`), its
  bytes miss every constant range (`fieldsOk`). A store or returning call that may overwrite a
  field forgets all fields and requires empty exit field lists. Tail calls require separation.
* `Fn`: the record. The points are parcel indices, `pcOf k = origin + 2k` with
  `origin = entry - 2 * start`, `size` is the number of 16-bit parcels, and `types`
  has an entry for the first parcel of each instruction and for no other. `loops` are intervals of
  the points with a measure.
* `Instr.effect`: the rule table, one `Effect` per instruction of the profile; every instruction it
  does not name is rejected.

The profile: every register-writing instruction of RV32IM (U10, docs/rv32/u10-arith.md).
U108 evaluates constant operands for `slli`, `srli`, `sltiu`, `and`, `or` and `andi` as RV32 words.
For low/high masks on zero the existing mask facts supply divisibility witnesses. Otherwise, when
constant evaluation does not apply, the type of
the result is a linear form for `addi`, `add`, `sub`, `slli`, `lui`, `xori -1` and for `sll` and `mul`
by a constant; a fresh word with facts for `andi` and `and` by a constant (`u mod 2^k` for a mask of
the low bits, `u - u mod 2^k` for `-2^k`, at most the constant otherwise), `srli` and `srl` by a
constant (below `2^(32 - n)`), `remu` by a constant, and the comparisons (0 or 1); and an unknown
word for the rest (`or`, `xor`, `ori`, `srai`, `sra`, `div*`, `rem`, `mulh*`, and the operations whose
operand is not a constant where a rule needs one). `lb`, `lbu`, `lh`, `lhu` and `lw`, whose result
is an unknown word unless an invariant field determines it (`lw`, U18a, or `lbu`/`lhu` within a
constant word field, U107) and whose address must lie inside a
borrowed byte range and be aligned (`loadOk`), or in the stack frame (`stackOk`), or be a word of the peripheral window (`ioLoadOk`, U14b:
`lw` only, a fresh unknown word every time); `sb`, `sh` and `sw`, whose address must lie inside a borrowed read-write byte range and
be aligned (`storeOk`), or in the stack frame (`stackOk`), or be a word of the peripheral window
outside every block of `ioDeny` (`ioStoreOk`, U14c: `sw` only, nothing recorded), and which change
no register; `beq`, `bne`, `blt`, `bge`, `bltu` and `bgeu` (all give facts: equality modulo 2^32, and
`a < b` of the words read unsigned or signed, U13); `jal x0`;
the return `jalr x0, 0(ra)`; and (units U19b and U19c, docs/rv32/u19-zicsr-design.md) a CSR
instruction that reads only a CSR of `csrRead` and writes only `mintthresh` (`csrOk`), whose result is
an unknown word, every time. An edge goes forward, or backward to the head of a loop that holds
its source and lowers the loop's measure, or (unit U16, docs/rv32/u16-back-tail.md) backward into a
tail (`Fn.tails`, a set of points no edge leaves) that does not hold its source. A signature that borrows byte ranges
(read-only or read-write, with word fields over parameters, U18a) and takes and gives nothing.

The frame (U8): sp is only ever written with a value `sp₀ + d`, `-stack ≤ d ≤ 0` (`succs`). A load or
store whose address is in `[sp, sp₀)` (`stackOk`: sp is the register's type, not below `sp₀ - stack`)
is allowed (the machine allows nothing below the current sp, `Perm.stackAt`); a 4-byte store at a
known `sp₀ + c` records a slot, a 4-byte load at a slot gives the register the slot's type, raising sp
drops the slots below it, any other store overlapping a slot drops it. This is how a callee-saved
register is saved and restored. `retOk` is unchanged.

Calls (U9b): `jal ra`, `c.jal`, and `auipc ra` followed by `jalr ra` through the constant it made,
to a callee in the function's table (`Fn.callees`: entry address, signature, code region). The callee is
verified in the same run (a closed set of functions, `Prog`, RV32/Sound/Prog.lean) and its region is
apart from this function's. At the call the callee's `in` registers have the types its signature asks
for (a parameter is the type of the register that carries it), its entry constraint follows, sp is
16-aligned, and the callee's stack fits in what is left of this function's (`callStackOk`). After it
returns, sp, gp, tp and s0 to s11 keep their types and the slots stay; the `out` registers have the
callee's types and the exit constraint is a fact; every other register is an unknown word. `auipc rd`
gives `rd` a constant. Calls through a register of unknown value are refused, and so is a callee with
a partial signature or a capability other than a borrowed byte range. (Unit
U15b) A callee may borrow global variables (constant-range capabilities, `globCap`) when this function
borrows each of them in a constant-range capability of the same or a stronger mode: the callee then
touches only bytes this function already treats as shared. (Unit U22a,
docs/rv32/u22-callee-cap-design.md (L1)) A callee may borrow a range over its parameters
(`lendCap`) that the call lends from an argument borrow of this function (`lendsFrom`): instantiated,
it lies inside that borrow, which is read-write if the callee's is, and misses this function's global
variables (`missesGlobs`), and the callee's borrows may be lent together (`lendSep`); all of it is
`lendOk`. Nothing of the lent bytes is recorded, so a range lent read-write holds any value after the
call, as a borrowed range always does here. (Unit U22b, (L2)) A lent range may have word
fields: a parameter that no `in` register gives is the type of this function's field at the address
of the callee's field of type `int(y)` (`fieldInst`, not trusted), each field of the callee is a field
of this function at the same address with an equal type (`fieldsLent`), and a range lent read-write
misses the fields or forgets them on return (`callDrops`). (Unit U22c, (L3)) A call (not a tail call) may
lend a range of this function's stack: a range `[sp₀ + c, sp₀ + c + n)` at or above the sp at the
call (`stackRange`), whose fields are the slots at the same offsets (`stackFieldsLent`); a parameter
may be the type of such a slot (`fieldInst`). The stack region misses the global variables and the
fields, so nothing else is asked. After the call the slots that a range lent read-write meets are
dropped (`keptSlot`): the callee may have written them.

The `in` clause of a kept register (unit U15c, `in gp: int(c)`, where `c` is `__global_pointer$`) is a
fact about the variable of the register's entry value (`keptInFacts`, part of `globFacts`), not the
register's type: the register keeps its entry value's variable, and a global variable addressed from
gp is a known constant. No instruction writes gp (`Effect.writesGp`, refused by `succs`), so gp holds
its entry value at every instruction: an interrupt handler, which addresses globals from gp, never
runs with another value. A callee with such
a clause is called like any other: its `in` registers must have the types it asks for, so the caller
needs the same fact (its own `in gp`).

Tail calls (U12, docs/rv32/u12-tail.md): `jal x0` (`c.j`) or `jalr x0` through a known constant to a
callee of the same table (`tailOk`). The function hands its return to the callee, so at the jump ra,
sp, gp, tp and s0 to s11 hold their entry values (the frame is torn down) and this function's exit
must follow from the callee's.

Dead points (U11, docs/rv32/u11-noreturn.md): a type whose facts contradict each other (`dead`: the
negation of one of them follows) is never reached. An edge from such a type is accepted whatever its
target (`edgeOk`), and so is the instruction at a point with such a type (`instr`). This is how a
call to `__assert_func` or `abort` is accepted: the branch that leads to it adds a fact that the
entry constraint contradicts, so the call is never made and nothing is asked of its callee.

Stops (unit U20b, docs/rv32/u20-noreturn-design.md): a call or jump to an address of `Fn.stops`
(the firmware's `abort` and `__assert_func`, which never return to their caller, ABORT-1) at a live
point is accepted as the end of that path (`stopOk`): the run leaves the function's region there, and
the theorem is `MeetsStop` with the function's stops (`Fn.check_sound_stop`). A function without
stops states `Meets` as before. (Unit U20c) A callee may have stops too: they are among its caller's
(`Prog.okAS`), and a call or tail call to it ends either as before or at one of the caller's stops.

Partial functions (unit U23b, docs/rv32/u23-may-loop-design.md): a function whose signature is
`partial` (`Typed.Sig.isPartial`) needs no measure on a backward edge to a loop head (`edgeOk0`); the
loop structure is required as before. Its theorem is `MeetsP` (no termination,
`Fn.check_soundP`); the others state `Meets` or `MeetsStop` as before (`Fn.check_sound_stop_in`
takes `isPartial = false`). (Unit U23c) A callee may be `partial` only if its caller is
(`Prog.okAS`, for every callee of the table, proved in the set or assumed): a total caller's theorem
uses its callees' `MeetsStop`, a `partial` caller's only their `MeetsP`.

Not trusted: nothing here is read to believe a result; the soundness theorem is.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed

/-! ## Types -/

/-- The type of a program point: the value type of some registers (a register not listed is any
    word, and x0 is `0`), facts about the index variables, and where the entailments get their
    certificates. -/
structure Ty where
  regs : List (Reg × IExpr)
  facts : List Constr
  certs : CertMode := .search
  /-- The stack slots: the 4-byte word at `sp₀ + c` (the entry sp plus `c`) is `int(e)`. -/
  slots : List (Int × IExpr) := []
  /-- Memory loads may no longer use the values of the entry fields. -/
  fieldsDropped : Bool := false
  savedWord : Option (IExpr × IExpr) := none
  deriving DecidableEq, Repr

namespace Ty
def reg (S : Ty) (r : Reg) : Option IExpr := if r = 0 then some (.lit 0) else S.regs.lookup r

/-- `rd` is `e` afterwards; a write to x0 changes nothing. -/
def setReg (S : Ty) (rd : Reg) (e : IExpr) : Ty :=
  if rd = 0 then S else { S with regs := (rd, e) :: S.regs.filter (·.1 != rd) }

def addFacts (S : Ty) (ps : List Constr) : Ty := { S with facts := ps ++ S.facts }

/-- `rd` is the unknown word `x`: `0 ≤ x < 2^32`. -/
def setAny (S : Ty) (rd : Reg) (x : Var) : Ty :=
  (S.setReg rd (.var x)).addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32))]

def maxVar (S : Ty) : Nat :=
  max (max (S.regs.foldr (fun p m => max p.2.maxVar m) 0) (S.facts.foldr (fun p m => max p.maxVar m) 0))
    (S.slots.foldr (fun p m => max p.2.maxVar m) 0)
end Ty

/-- `a ≡ b (mod 2^32)`. -/
def eqMod32 (a b : IExpr) : Constr := .dvd (2 ^ 32) (a.sub b)

/-! ## The rule table -/

/-- How the value an instruction writes is typed: as a linear form of the operands' types, or as
    a fresh variable `x` with facts about it (`Form.tyx`). `Form.Writes` (RV32/Sound/Arith.lean) says
    what each means of the word; `Form.sound` proves it. -/
inductive Form
  /-- `rs1 + sext(imm)`. -/
  | addi (rs1 : Reg) (imm : BitVec 12)
  /-- `rs1 + rs2`. -/
  | add (rs1 rs2 : Reg)
  /-- `rs1 << sh`. -/
  | slli (rs1 : Reg) (sh : BitVec 5)
  /-- The constant `w` (`lui`). -/
  | const (w : Word)
  /-- `rs1 - rs2`. -/
  | sub (rs1 rs2 : Reg)
  /-- `rs1 << (rs2 mod 32)`. -/
  | sll (rs1 rs2 : Reg)
  /-- `rs1 >> (rs2 mod 32)`. -/
  | srl (rs1 rs2 : Reg)
  /-- `rs1 * rs2`. -/
  | mul (rs1 rs2 : Reg)
  /-- `rs1 ^ sext(imm)`. -/
  | xori (rs1 : Reg) (imm : BitVec 12)
  /-- `rs1 & sext(imm)`. -/
  | andi (rs1 : Reg) (imm : BitVec 12)
  /-- `rs1 & rs2`. -/
  | and (rs1 rs2 : Reg)
  | or (rs1 rs2 : Reg)
  | ori (rs1 : Reg) (imm : BitVec 12)
  /-- `rs1 >> sh`. -/
  | srli (rs1 : Reg) (sh : BitVec 5)
  | srai (rs1 : Reg) (sh : BitVec 5)
  | mulhu (rs1 rs2 : Reg)
  | div (rs1 rs2 : Reg)
  | rem (rs1 rs2 : Reg)
  | divu (rs1 rs2 : Reg)
  /-- `rs1 % rs2` unsigned (`rs1` when `rs2` is 0). -/
  | remu (rs1 rs2 : Reg)
  | sltiu (rs1 : Reg) (imm : BitVec 12)
  | slti (rs1 : Reg) (imm : BitVec 12)
  | sltu (rs1 rs2 : Reg)
  | slt (rs1 rs2 : Reg)
  /-- No linear form: an unknown word. -/
  | any
  deriving DecidableEq, Repr

/-- What an instruction does, as far as the checker is concerned. -/
inductive Effect
  /-- Write `rd`, and continue at the next instruction. -/
  | write (rd : Reg) (form : Form)
  /-- A conditional branch by `off` bytes from its own address. -/
  | branch (op : BrOp) (rs1 rs2 : Reg) (off : Word)
  /-- `jal x0, off`: continue `off` bytes from the instruction's address. -/
  | jump (off : Word)
  /-- `jalr x0, 0(ra)`: return. -/
  | ret
  /-- `jal ra, off` or `jalr ra, off(rs1)`: a call, checked by `Fn.callAfter`. -/
  | call
  /-- `auipc rd, imm`: `rd` is the constant `pc + (imm << 12)`. -/
  | auipc (rd : Reg) (imm : BitVec 20)
  /-- A load of `op.width` bytes, `rd := mem[rs1 + off]`, continuing at the next instruction. -/
  | load (op : LdOp) (rd rs1 : Reg) (off : BitVec 12)
  /-- A store of `op.width` bytes, `mem[rs1 + off] := rs2`, continuing at the next instruction. -/
  | store (op : StOp) (rs1 rs2 : Reg) (off : BitVec 12)
  /-- Outside the profile. -/
  | reject
  deriving DecidableEq, Repr

/-- A CSR instruction the checker accepts: the CSR clause of `InstrOk`, decided. It reads only a CSR
    of `csrRead` (unit U19b) and writes only one of `csrWrite`, `mintthresh` (unit U19c). `rd` gets
    the value read: an unknown word, since every CSR may hold any value after every step
    (`Perm.Havoc`); the value written is not recorded, since nothing reads it back. -/
def csrOk (op : CsrOp) (rd : Reg) (src : CsrSrc) (c : BitVec 12) : Bool :=
  (!op.reads rd || decide (c ∈ csrRead)) && (!op.writes src || decide (c ∈ csrWrite))

/-- The rule table. -/
def Instr.effect : Instr → Effect
  | .lui rd imm => .write rd (.const (imm.setWidth 32 <<< 12))
  | .iop .addi rd rs1 imm => .write rd (.addi rs1 imm)
  | .iop .slti rd rs1 imm => .write rd (.slti rs1 imm)
  | .iop .sltiu rd rs1 imm => .write rd (.sltiu rs1 imm)
  | .iop .xori rd rs1 imm => .write rd (.xori rs1 imm)
  | .iop .ori rd rs1 imm => .write rd (.ori rs1 imm)
  | .iop .andi rd rs1 imm => .write rd (.andi rs1 imm)
  | .shift .slli rd rs1 sh => .write rd (.slli rs1 sh)
  | .shift .srli rd rs1 sh => .write rd (.srli rs1 sh)
  | .shift .srai rd rs1 sh => .write rd (.srai rs1 sh)
  | .rop .add rd rs1 rs2 => .write rd (.add rs1 rs2)
  | .rop .sub rd rs1 rs2 => .write rd (.sub rs1 rs2)
  | .rop .sll rd rs1 rs2 => .write rd (.sll rs1 rs2)
  | .rop .slt rd rs1 rs2 => .write rd (.slt rs1 rs2)
  | .rop .sltu rd rs1 rs2 => .write rd (.sltu rs1 rs2)
  | .rop .xor rd _ _ => .write rd .any
  | .rop .srl rd rs1 rs2 => .write rd (.srl rs1 rs2)
  | .rop .sra rd _ _ => .write rd .any
  | .rop .or rd rs1 rs2 => .write rd (.or rs1 rs2)
  | .rop .and rd rs1 rs2 => .write rd (.and rs1 rs2)
  | .rop .mul rd rs1 rs2 => .write rd (.mul rs1 rs2)
  | .rop .mulh rd _ _ => .write rd .any
  | .rop .mulhsu rd _ _ => .write rd .any
  | .rop .mulhu rd rs1 rs2 => .write rd (.mulhu rs1 rs2)
  | .rop .div rd rs1 rs2 => .write rd (.div rs1 rs2)
  | .rop .divu rd rs1 rs2 => .write rd (.divu rs1 rs2)
  | .rop .rem rd rs1 rs2 => .write rd (.rem rs1 rs2)
  | .rop .remu rd rs1 rs2 => .write rd (.remu rs1 rs2)
  | .branch op rs1 rs2 off => .branch op rs1 rs2 (off.signExtend 32)
  | .jal rd off => if rd = 0 then .jump (off.signExtend 32) else if rd = Reg.ra then .call else .reject
  | .jalr rd rs1 off =>
    if rd = 0 ∧ rs1 = Reg.ra ∧ off = 0 then .ret else if rd = Reg.ra then .call else .reject
  | .auipc rd imm => .auipc rd imm
  | .load op rd rs1 off => .load op rd rs1 off
  | .store op rs1 rs2 off => .store op rs1 rs2 off
  | .csr op rd src c => if csrOk op rd src c then .write rd .any else .reject

/-- The instruction writes gp (2026-12-05): a register write, a load or an `auipc` into gp. `jal` and
    `jalr` into gp are `reject` already. -/
def Effect.writesGp : Effect → Bool
  | .write rd _ | .load _ rd _ _ | .auipc rd _ => decide (rd = Reg.gp)
  | _ => false

/-- The constant a type says a register has: no variable in it. -/
def litOf (e : Option IExpr) : Option Int :=
  e.bind fun e => if e.terms.isEmpty then some e.const else none

/-- The facts `0 ≤ x < 2^32` of an unknown word. -/
def wordFacts (x : Var) : List Constr := [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32))]

/-- The `k ≤ 32` with `c = 2^k - 1` (a mask of the low bits), if any. -/
def lowK (c : Nat) : Option Nat := (List.range 33).find? fun k => c == 2 ^ k - 1
/-- The `k ≤ 32` with `c = 2^32 - 2^k` (a mask of the high bits), if any. -/
def highK (c : Nat) : Option Nat := (List.range 33).find? fun k => c == 2 ^ 32 - 2 ^ k

def maskWitness (imm : BitVec 12) : Bool :=
  let mask := (imm.signExtend 32).toNat
  (lowK mask).isSome || (highK mask).isSome

/-- The type of the written value, if it is a linear form of types the point has (exact: the word is
    that expression modulo 2^32). The sp rule needs this. -/
def Form.ty (S : Ty) : Form → Option IExpr
  | .addi rs1 imm => (S.reg rs1).map fun a => a.add (.lit imm.toInt)
  | .add rs1 rs2 =>
    match S.reg rs1, S.reg rs2 with
    | some a, some b => some (a.add b)
    | _, _ => none
  | .slli rs1 sh =>
    match litOf (S.reg rs1) with
    | some c => some (.lit ((BitVec.ofInt 32 c) <<< sh.toNat).toNat)
    | none => (S.reg rs1).map fun a => a.smul (2 ^ sh.toNat)
  | .srli rs1 sh =>
    (litOf (S.reg rs1)).map fun c => .lit ((BitVec.ofInt 32 c) >>> sh.toNat).toNat
  | .srai rs1 sh =>
    (litOf (S.reg rs1)).map fun c => .lit (evalSh .srai (BitVec.ofInt 32 c) sh.toNat).toNat
  | .ori rs1 imm =>
    (litOf (S.reg rs1)).map fun c => .lit (evalI .ori (BitVec.ofInt 32 c) (imm.signExtend 32)).toNat
  | .sltiu rs1 imm =>
    (litOf (S.reg rs1)).map fun c => .lit (bool32 ((BitVec.ofInt 32 c).ult (imm.signExtend 32))).toNat
  | .slti rs1 imm =>
    (litOf (S.reg rs1)).map fun c => .lit (evalI .slti (BitVec.ofInt 32 c) (imm.signExtend 32)).toNat
  | .sltu rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (evalR .sltu (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .slt rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (evalR .slt (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .div rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (rvDiv (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .rem rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (rvRem (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .divu rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (rvDivu (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .remu rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (rvRemu (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .mulhu rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (evalR .mulhu (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)).toNat)
    | _, _ => none
  | .andi rs1 imm =>
    -- Keep the mask facts for a known zero, which can supply divisibility witnesses.
    (litOf (S.reg rs1)).bind fun c =>
      if BitVec.ofInt 32 c = 0 ∧ maskWitness imm then none
      else some (.lit (BitVec.ofInt 32 c &&& imm.signExtend 32).toNat)
  | .and rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (BitVec.ofInt 32 a &&& BitVec.ofInt 32 b).toNat)
    | _, _ => none
  | .or rs1 rs2 =>
    match litOf (S.reg rs1), litOf (S.reg rs2) with
    | some a, some b => some (.lit (BitVec.ofInt 32 a ||| BitVec.ofInt 32 b).toNat)
    | _, _ => none
  | .const w => some (.lit w.toNat)
  | .sub rs1 rs2 =>
    match S.reg rs1, S.reg rs2 with
    | some a, some b => some (a.sub b)
    | _, _ => none
  | .sll rs1 rs2 =>
    match S.reg rs1, litOf (S.reg rs2) with
    | some a, some c => some (a.smul (2 ^ (c % 32).toNat))
    | _, _ => none
  | .mul rs1 rs2 =>
    match S.reg rs1, litOf (S.reg rs2) with
    | some a, some c => some (a.smul c)
    | _, _ =>
      match litOf (S.reg rs1), S.reg rs2 with
      | some c, some b => some (b.smul c)
      | _, _ => none
  | .xori rs1 imm => if imm.toInt = -1 then (S.reg rs1).map fun a => (IExpr.lit (-1)).sub a else none
  | _ => none

/-- `x` is `a mod 2^k`: `0 ≤ x < 2^k` and `2^k ∣ a - x`. -/
def lowTy (a : Option IExpr) (x : Var) (k : Nat) : IExpr × List Constr :=
  match a with
  | some a => (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ k)), .dvd (2 ^ k) (a.sub (.var x))])
  | none => (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ k))])

/-- The type of `u & c`, `u` of type `a`, `0 ≤ c < 2^32`: a mask of the low `k` bits gives `u mod 2^k`;
    a mask `-2^k` gives `u - (u mod 2^k)`, a multiple of `2^k`; any other mask a value at most `c`. -/
def maskTy (a : Option IExpr) (x : Var) (c : Nat) : IExpr × List Constr :=
  match lowK c with
  | some k => lowTy a x k
  | none =>
    match highK c, a with
    | some k, some a =>
      (a.sub (.var x), [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ k)), .dvd (2 ^ k) (a.sub (.var x))])
    | _, _ => (.var x, [.le (.lit 0) (.var x), .le (.var x) (.lit c)])

/-- The type of `u % c` unsigned, `u` of type `a`, `0 < c < 2^32`: for a power of two `c = 2^k` as
    `u mod 2^k`, otherwise a value below `c`. -/
def remuTy (a : Option IExpr) (x : Var) (c : Nat) : IExpr × List Constr :=
  if c = 0 then (.var x, wordFacts x) else
  match lowK (c - 1) with
  | some k => lowTy a x k
  | none => (.var x, [.le (.lit 0) (.var x), .le (.var x) (.lit (c - 1))])

/-- The four cases for normalizing a divisor to an unsigned byte by a logical right shift. -/
def srlByteFact (d k : IExpr) : Constr :=
  -- This form avoids a product of cases when checking the bound on
  -- incoming edges. Distributing the negation of four triples is costly.
  let limit (shift bound : Int) :=
    Constr.or (.not (.eq k (.lit shift))) (.lt d (.lit bound))
  .and (.le (.lit 0) d) (.and
    (.or (.eq k (.lit 0)) (.or (.eq k (.lit 8)) (.or (.eq k (.lit 16)) (.eq k (.lit 24)))))
    (.and (limit 0 256) (.and (limit 8 65536) (.and (limit 16 16777216) (limit 24 4294967296)))))

def hasSrlByteFact (S : Ty) (rs1 rs2 : Reg) : Bool :=
  match S.reg rs1, S.reg rs2 with
  | some d, some k => decide (srlByteFact d k ∈ S.facts)
  | _, _ => false

def boolFacts (x : Var) : List Constr := [.le (.lit 0) (.var x), .le (.var x) (.lit 1)]

/-- The result of comparing 255 with the unsigned representative of `d`. -/
def sltu255Fact (x : Var) (d : IExpr) : Constr :=
  .or (.not (.and (.le (.lit 0) d) (.lt d (.lit (2 ^ 32)))))
    (.or (.and (.eq (.var x) (.lit 0)) (.le d (.lit 255)))
      (.and (.eq (.var x) (.lit 1)) (.lt (.lit 255) d)))

/-- Unsigned (d - 1) / d vanishes when d represents a positive word. -/
def predDivFact (x : Var) (d : IExpr) : Constr :=
  .or (.not (.and (.le (.lit 1) d) (.lt d (.lit (2 ^ 32)))))
    (.eq (.var x) (.lit 0))

/-- The type of the written value and the facts about the fresh variable `x` that it uses
    (`x` is not a variable of the point's type). A linear form has no facts. -/
def Form.tyx (S : Ty) (x : Var) (form : Form) : IExpr × List Constr :=
  match form.ty S with
  | some e => (e, [])
  | none =>
    match form with
    | .sll a _ =>
      if litOf (S.reg a) = some 1 then
        (.var x, .le (.lit 1) (.var x) :: wordFacts x)
      else match S.reg a with
        | some d => (.var x, .or (.not (.eq d (.lit 1))) (.le (.lit 1) (.var x)) :: wordFacts x)
        | none => (.var x, wordFacts x)
    | .divu a b =>
      match S.reg b with
      | some d =>
        if S.reg a = some ((IExpr.lit (-1)).add d) then
          (.var x, predDivFact x d :: wordFacts x)
        else (.var x, wordFacts x)
      | none => (.var x, wordFacts x)
    | .srli _ sh => (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ (32 - sh.toNat)))])
    | .srl rs1 rs2 =>
      match litOf (S.reg rs2) with
      | some c => (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ (32 - (c % 32).toNat)))])
      | none =>
        if hasSrlByteFact S rs1 rs2 then
          (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit 256)])
        else (.var x, wordFacts x)
    | .andi rs1 imm => maskTy (S.reg rs1) x (imm.toInt % 2 ^ 32).toNat
    | .and rs1 rs2 =>
      match litOf (S.reg rs2), litOf (S.reg rs1) with
      | some c, _ => maskTy (S.reg rs1) x (c % 2 ^ 32).toNat
      | none, some c => maskTy (S.reg rs2) x (c % 2 ^ 32).toNat
      | none, none => (.var x, wordFacts x)
    | .remu rs1 rs2 =>
      match litOf (S.reg rs2) with
      | some c => remuTy (S.reg rs1) x (c % 2 ^ 32).toNat
      | none => (.var x, wordFacts x)
    | .sltu rs1 rs2 =>
      match litOf (S.reg rs1), S.reg rs2 with
      | some c, some d =>
        (.var x, if c % 2 ^ 32 = 255 then sltu255Fact x d :: boolFacts x else boolFacts x)
      | _, _ => (.var x, boolFacts x)
    | .sltiu .. | .slti .. | .slt .. => (.var x, boolFacts x)
    | _ => (.var x, wordFacts x)

/-- `lo ≤ e < lo + 2^32`: a register of type `e` reads as `e` itself in the window from `lo`
    (unsigned `lo = 0`, signed `lo = -2^31`), since its word is `e` modulo 2^32. -/
def inWindow (lo : Int) (e : IExpr) : Constr := .and (.le (.lit lo) e) (.lt e (.lit (lo + 2 ^ 32)))

/-- How a comparison with the window from `lo` reads a register of type `e` (unit U13): a constant
    as its representative in the window, with no condition; any other `e` as itself, on condition
    that it lies in the window. -/
def cmpRead (lo : Int) (e : IExpr) : IExpr × Option Constr :=
  match litOf (some e) with
  | some c => (.lit (lo + (c - lo) % 2 ^ 32), none)
  | none => (e, some (inWindow lo e))

/-- `p`, or `¬g ∨ p` on condition `g`. -/
def onlyIf : Option Constr → Constr → Constr
  | none, p => p
  | some g, p => .or (.not g) p

/-- Both conditions. -/
def andCond : Option Constr → Option Constr → Option Constr
  | none, h => h
  | some g, none => some g
  | some g, some h => some (.and g h)

/-- What `a < b` in the window from `lo` tells the two arms: `a < b` on the one where it holds and
    `b ≤ a` on the other, each on condition that the operands that are not constants lie in the
    window (the facts are unconditional, so the Rust and Lean checkers add the same ones). -/
def ltFacts (lo : Int) (a b : IExpr) : Constr × Constr :=
  let (a', ga) := cmpRead lo a
  let (b', gb) := cmpRead lo b
  let g := andCond ga gb
  (onlyIf g (.lt a' b'), onlyIf g (.le b' a'))

/-- What a branch tells the two successors: `beq` and `bne` between registers whose types are
    known say that the two are, or are not, equal modulo 2^32; `bltu`/`bgeu` (unsigned, the window
    `[0, 2^32)`) and `blt`/`bge` (signed, `[-2^31, 2^31)`) say `a < b` or `b ≤ a` of what the words
    read as (`ltFacts`). -/
def brFacts (S : Ty) (op : BrOp) (rs1 rs2 : Reg) : List Constr × List Constr :=
  match op, S.reg rs1, S.reg rs2 with
  | .beq, some a, some b => ([eqMod32 a b], [.not (eqMod32 a b)])
  | .bne, some a, some b => ([.not (eqMod32 a b)], [eqMod32 a b])
  | .bltu, some a, some b => let p := ltFacts 0 a b; ([p.1], [p.2])
  | .bgeu, some a, some b => let p := ltFacts 0 a b; ([p.2], [p.1])
  | .blt, some a, some b => let p := ltFacts (-2 ^ 31) a b; ([p.1], [p.2])
  | .bge, some a, some b => let p := ltFacts (-2 ^ 31) a b; ([p.2], [p.1])
  | _, _, _ => ([], [])

/-! ## The function record -/

/-- What the checker needs about one function. -/
structure Fn where
  sig : Sig
  /-- Entry address (2-aligned) and the number of 16-bit parcels. -/
  entry : Word
  size : Nat
  /-- Parcel index of the entry within the checked code region. -/
  start : Nat := 0
  /-- The variable standing for the entry value of each kept register: `ra`, then
      `preservedRegs` (sp, gp, tp, s0 to s11). -/
  regVar : List (Reg × Var)
  /-- The loops: intervals of parcel indices, each with the variables its head rebinds and a
      measure that every backward edge to the head lowers. Nested or apart. -/
  loops : List Loop := []
  /-- The record: the type before the instruction that starts at each parcel index. -/
  types : List (Nat × Ty)
  /-- Fresh variables are allocated from here up. -/
  fresh : Nat
  entryCerts : CertMode := .search
  /-- The callees a call may go to: the entry address, the signature, and the code region (the
      callee's own and those of its callees, which the callee is verified in). -/
  callees : List (Word × Sig × Dom) := []
  /-- (unit U16, docs/rv32/u16-back-tail.md) The tails: sets of points that no edge leaves. A
      backward edge into a tail that does not hold its source needs no loop. -/
  tails : List (List Nat) := []
  /-- (unit U20b, docs/rv32/u20-noreturn-design.md) The stops: entries of functions that never
      return to their caller (ABORT-1 in docs/isa/trust.md). A call or jump to one of them at a live
      point ends the path (`stopOk`), and the function meets its signature or reaches one of them
      (`MeetsStop`). -/
  stops : List Word := []
  deriving Repr

/-- Point `k` lies in the loop's interval. -/
def inLoop (L : Loop) (k : Nat) : Bool := decide (L.head ≤ k) && decide (k ≤ L.last)

/-- The registers the return check compares with their entry values. -/
def keptRegs : List Reg := Reg.ra :: preservedRegs

namespace Fn
variable (f : Fn)

def origin : Word := f.entry - BitVec.ofNat 32 (2 * f.start)

def pcOf (k : Nat) : Word := f.origin + BitVec.ofNat 32 (2 * k)
def tyAt (k : Nat) : Option Ty := f.types.lookup k

-- BEGIN generated by scripts/rv32/frame-bodies.py
/-- Complete bodies using fixed frame helpers in the rev 1.0 ROM. -/
def romBody : Array Half :=
  if f.entry == 0x4001bd5a then
    #[0x92ef, 0x1c81, 0x14b7, 0x2080, 0x842a, 0x0485, 0x4905, 0xe019,
      0x906f, 0x1dc1, 0x8522, 0x30ef, 0x70e1, 0x053d, 0x050a, 0x9526,
      0x0793, 0xfff4, 0x0023, 0x0125, 0x8c7d, 0xb7d5]
  else if f.entry == 0x4001f7fc then
    #[0x52ef, 0x70c1, 0x0993, 0x0036, 0x1141, 0x8aaa, 0x8a2e, 0x8432,
      0xd993, 0x0029, 0x4481, 0x4b11, 0xc563, 0x0134, 0x0141, 0x506f,
      0x7221, 0xc602, 0x8922, 0x7363, 0x008b, 0x4911, 0x85d2, 0x864a,
      0x0068, 0x60ef, 0x6351, 0x8793, 0x0144, 0x4732, 0x078a, 0x97d6,
      0xc798, 0x0433, 0x4124, 0x9a4a, 0x0485, 0xb7f9]
  else if f.entry == 0x400250d6 then
    #[0xf2ef, 0x64d0, 0xa0ef, 0xc40f, 0x3513, 0x0015, 0xf06f, 0x6650]
  else if f.entry == 0x40025340 then
    #[0xf2ef, 0x3e30, 0x1141, 0x842a, 0x0493, 0x07f0, 0x8522, 0xc62e,
      0x30ef, 0x4ee1, 0x45b2, 0xebe3, 0xfea4, 0x8522, 0x30ef, 0x6501,
      0x4501, 0x0141, 0xf06f, 0x3e30]
  else if f.entry == 0x40025368 then
    #[0xf2ef, 0x3bb0, 0x842a, 0x8522, 0x30ef, 0x4ce1, 0xfd6d, 0xf06f,
      0x3d10]
  else if f.entry == 0x40025394 then
    #[0xf2ef, 0x38f0, 0x842a, 0x8522, 0x30ef, 0x4b41, 0xdd6d, 0x8522,
      0x30ef, 0x6141, 0xf06f, 0x39f0]
  else if f.entry == 0x400253ac then
    #[0xf2ef, 0x3770, 0x84aa, 0x842e, 0x30ef, 0x49c1, 0xc909, 0x8526,
      0x30ef, 0x5fc1, 0x0023, 0x00a4, 0x4501, 0xf06f, 0x3810, 0x4505,
      0xbfed]
  else if f.entry == 0x400253ce then
    #[0xf2ef, 0x3550, 0x55fd, 0x842a, 0x30ef, 0x2fa1, 0x4585, 0x8522,
      0x30ef, 0x30e1, 0xf06f, 0x3650]
  else if f.entry == 0x400253e6 then
    #[0xf2ef, 0x33d0, 0x55fd, 0x842a, 0x30ef, 0x2e21, 0x4585, 0x8522,
      0x30ef, 0x2e61, 0xf06f, 0x34d0]
  else if f.entry == 0x4002542c then
    #[0xf2ef, 0x2f70, 0x80ef, 0xe1ef, 0xf06f, 0x3130]
  else if f.entry == 0x40025512 then
    #[0xf2ef, 0x2110, 0x4711, 0x1663, 0x00e5, 0xf0ef, 0xb87f, 0xf06f,
      0x2270, 0x4709, 0x6de3, 0xfea7, 0xf0ef, 0xe3ff, 0xbfcd]
  else if f.entry == 0x40029994 then
    #[0xb2ef, 0x5660, 0x415c, 0x84aa, 0x715d, 0xab83, 0x04c7, 0x8a2e,
      0x8432, 0x89b6, 0x4501, 0xe119, 0x9563, 0x0009, 0x6161, 0xb06f,
      0x5800, 0x0613, 0x0400, 0x0593, 0x0ff0, 0x0808, 0xc0ef, 0x5cf0,
      0x4088, 0x875e, 0x0074, 0x411c, 0x864e, 0x85a2, 0x579c, 0x0933,
      0x0134, 0x9782, 0x8aaa, 0x4532, 0x07b3, 0x0155, 0xf363, 0x0127,
      0x893e, 0x081c, 0x0b33, 0x4089, 0x0533, 0x40a4, 0x85d2, 0x953e,
      0x865a, 0xc0ef, 0x46d0, 0x40dc, 0x4581, 0x8526, 0x57dc, 0x9782,
      0xf555, 0x40dc, 0x4632, 0x0433, 0x4124, 0x47bc, 0x86d6, 0x080c,
      0x8526, 0x9782, 0x99a2, 0x4432, 0x9a5a, 0x9456, 0xb769]
  else if f.entry == 0x4002c076 then
    #[0x82ef, 0x6ad0, 0x1141, 0xc636, 0x842a, 0xc125, 0xc42e, 0xc1b5,
      0x0793, 0xfff6, 0x8ff1, 0x84b2, 0xefa9, 0xce21, 0xf0ef, 0xdc5f,
      0x0937, 0x4085, 0x2783, 0xfd89, 0x45a2, 0x46b2, 0x4fdc, 0x4808,
      0x862e, 0x85a6, 0x9782, 0x84aa, 0xc50d, 0x2783, 0xfd89, 0x579c,
      0x9782, 0x405c, 0x8533, 0x40a7, 0x2783, 0xfd89, 0xc048, 0x43bc,
      0x9782, 0x405c, 0x8533, 0x40a7, 0x441c, 0xc048, 0x7363, 0x00f5,
      0xc408, 0x8522, 0xf0ef, 0xd99f, 0x8426, 0x8522, 0x0141, 0x806f,
      0x6630, 0x4401, 0xbfdd]
  else if f.entry == 0x4002c2f2 then
    #[0x82ef, 0x4010, 0x491c, 0x4d85, 0x1141, 0xdd13, 0x0147, 0xdc13,
      0x00e7, 0xdc93, 0x0177, 0xf693, 0x01f7, 0x7d13, 0x007d, 0x8395,
      0x8aaa, 0x4401, 0x4a01, 0x7c13, 0x03fc, 0x462d, 0xfc93, 0x0ffc,
      0x9833, 0x01ad, 0xf993, 0x0077, 0x5663, 0x10da, 0x0bb3, 0x034c,
      0x9333, 0x014d, 0x1893, 0x002a, 0x4b01, 0x0b8a, 0xa041, 0xa503,
      0x020a, 0xa783, 0x01ca, 0x955e, 0x97c6, 0x2903, 0x0005, 0xa503,
      0x018a, 0xae03, 0x0007, 0x97b3, 0x016d, 0x7533, 0x00a3, 0xf7b3,
      0x01c7, 0xe539, 0xc7b9, 0x147d, 0x1363, 0x000e, 0x147d, 0x8463,
      0x052a, 0x2483, 0x0049, 0xf793, 0x0014, 0xe391, 0x147d, 0xf793,
      0x0024, 0xc391, 0x147d, 0x98f1, 0x07b3, 0x0099, 0x0791, 0xe89d,
      0xf6b7, 0x4003, 0xf637, 0x4003, 0xf537, 0x4003, 0x8693, 0x4706,
      0x0613, 0x5146, 0x0593, 0x05e0, 0x0513, 0x6e85, 0x90ef, 0xc57f,
      0xffc5, 0x8363, 0x012a, 0x147d, 0x0b05, 0x0b91, 0x41e3, 0xf98b,
      0x0a05, 0xb79d, 0x43dc, 0xf513, 0x0017, 0xc111, 0x147d, 0x8b89,
      0xe391, 0x147d, 0x6363, 0x0096, 0x147d, 0xf163, 0x0394, 0xc7b3,
      0x038c, 0x4501, 0xc4b3, 0x02f4, 0x1463, 0x00aa, 0x0363, 0x009b,
      0x147d, 0x2903, 0x0089, 0x9ee3, 0xf72a, 0xbf7d, 0x8526, 0xc642,
      0xc446, 0xc236, 0xc01a, 0x30ef, 0x1020, 0x45fd, 0x87b3, 0x40a5,
      0x4832, 0x87b3, 0x41a7, 0x0713, 0x0200, 0xd4b3, 0x00f4, 0x0533,
      0x40a7, 0xc4b3, 0x0104, 0x0533, 0x4135, 0x462d, 0x48a2, 0x4692,
      0x4302, 0xbf5d, 0x8522, 0x0141, 0x806f, 0x2f50]
  else if f.entry == 0x4003870e then
    #[0xc2ef, 0x815f, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x06b7,
      0x0008, 0x8f55, 0xd398, 0xf0ef, 0xf8df, 0xc06f, 0x81ff]
  else if f.entry == 0x4003872c then
    #[0xc2ef, 0xff6f, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x06b7,
      0xfff8, 0x16fd, 0x8f75, 0xd398, 0xf0ef, 0xf6df, 0xc06f, 0xffef]
  else if f.entry == 0x400387bc then
    #[0xc2ef, 0xf66f, 0x0437, 0x0006, 0x942a, 0x0432, 0x501c, 0x0737,
      0x0080, 0x84aa, 0x8fd9, 0xd01c, 0xf0ef, 0xeddf, 0x501c, 0x0737,
      0xff80, 0x177d, 0x8ff9, 0xd01c, 0x8526, 0xf0ef, 0xecbf, 0xc06f,
      0xf5cf]
  else if f.entry == 0x400387ee then
    #[0xc2ef, 0xf34f, 0x0437, 0x0006, 0x942a, 0x0432, 0x501c, 0x0737,
      0x0040, 0x84aa, 0x8fd9, 0xd01c, 0xf0ef, 0xeabf, 0x501c, 0x0737,
      0xffc0, 0x177d, 0x8ff9, 0xd01c, 0x8526, 0xf0ef, 0xe99f, 0xc06f,
      0xf2af]
  else if f.entry == 0x40038820 then
    #[0xc2ef, 0xf02f, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x06b7,
      0x0004, 0x8f55, 0xd398, 0xf0ef, 0xe7bf, 0xc06f, 0xf0cf]
  else if f.entry == 0x400388b8 then
    #[0xc2ef, 0xe6af, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x4bd4, 0x767d,
      0x9713, 0x0105, 0x8ef1, 0x8351, 0x8f55, 0xcbd8, 0x4bd8, 0x06b7,
      0x00f0, 0x05d2, 0x8df5, 0x06b7, 0xff10, 0x16fd, 0x8f75, 0x8dd9,
      0xcbcc, 0xf0ef, 0xdc7f, 0xc06f, 0xe58f]
  else if f.entry == 0x40038932 then
    #[0xc2ef, 0xdf0f, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x8985,
      0x9b79, 0x8f4d, 0xd398, 0xf0ef, 0xd69f, 0xc06f, 0xdfaf]
  else if f.entry == 0x40038950 then
    #[0xc2ef, 0xdd2f, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x0592,
      0xf593, 0x0305, 0x7713, 0xfcf7, 0x8dd9, 0xd38c, 0xf0ef, 0xd45f,
      0xc06f, 0xdd6f]
  else if f.entry == 0x40038974 then
    #[0xc2ef, 0xdaef, 0x07b7, 0x0006, 0x97aa, 0x07b2, 0x5398, 0x058a,
      0x89b1, 0x9b4d, 0x8dd9, 0xd38c, 0xf0ef, 0xd25f, 0xc06f, 0xdb6f]
  else #[]

/-- Fixed ROM fragments. Each entry uses a complete suffix. -/
def romHelper (base : Word) : Array Half :=
  if base == 0x40034ef2 || base == 0x40034efa || base == 0x40034f08 then
    #[0x7139, 0x4301, 0xc66e, 0xa019, 0x7139, 0x5341, 0xc86a, 0xca66,
      0xcc62, 0xce5e, 0xa019, 0x7139, 0x5301, 0xd05a, 0xd256, 0xd452,
      0xd64e, 0xd84a, 0xda26, 0xdc22, 0xde06, 0x0133, 0x4061, 0x8282].extract ((base.toNat - 0x40034ef2) / 2) 24
  else if base == 0x40034f22 then
    #[0x1141, 0xc04a, 0xc226, 0xc422, 0xc606, 0x8282]
  else if base == 0x40034f2e || base == 0x40034f32 || base == 0x40034f3c || base == 0x40034f46 then
    #[0x4db2, 0x0141, 0x4d02, 0x4c92, 0x4c22, 0x4bb2, 0x0141, 0x4b02,
      0x4a92, 0x4a22, 0x49b2, 0x0141, 0x4902, 0x4492, 0x4422, 0x40b2,
      0x0141, 0x8082].extract ((base.toNat - 0x40034f2e) / 2) 18
  else #[]

def romRestoreFor (save : Word) : Word :=
  if save == 0x40034ef2 then 0x40034f2e
  else if save == 0x40034efa then 0x40034f32
  else if save == 0x40034f08 then 0x40034f3c
  else if save == 0x40034f22 then 0x40034f46
  else 0
-- END generated by scripts/rv32/frame-bodies.py

def romSave : Word :=
  match f.romBody[0]?.bind (fun lo => decodeAt lo f.romBody[1]?) with
  | some ⟨.jal rd off, 4⟩ => if rd = 5 then f.entry + off.signExtend 32 else 0
  | _ => 0

def romRestore : Word := romRestoreFor f.romSave

def romFrame : Bool :=
  let restore := f.romRestore
  restore != 0 && f.size == (restore - f.entry).toNat / 2 + (romHelper restore).size

def romHelperDom : Dom :=
  [f.romSave, f.romRestore].map fun base => (base, 2 * (romHelper base).size)

/-- Adding 2^31 parcels selects another typing at the same 32-bit PC. -/
def linkedFill : Bool := f.entry == 0x4003678e && f.start == 0 && f.size == 0x8000003c

def fillBytes : Array Half :=
  #[ 0x433d, 0x872a, 0x7363, 0x02c3, 0x7793, 0x00f7, 0xefbd, 0xe5ad,
    0x7693, 0xff06, 0x8a3d, 0x96ba, 0xc30c, 0xc34c, 0xc70c, 0xc74c,
    0x0741, 0x6be3, 0xfed7, 0xe211, 0x8082, 0x06b3, 0x40c3, 0x068a,
    0x0297, 0x0000, 0x9696, 0x8067, 0x00a6, 0x0723, 0x00b7, 0x06a3,
    0x00b7, 0x0623, 0x00b7, 0x05a3, 0x00b7, 0x0523, 0x00b7, 0x04a3,
    0x00b7, 0x0423, 0x00b7, 0x03a3, 0x00b7, 0x0323, 0x00b7, 0x02a3,
    0x00b7, 0x0223, 0x00b7, 0x01a3, 0x00b7, 0x0123, 0x00b7, 0x00a3,
    0x00b7, 0x0023, 0x00b7, 0x8082, 0xf593, 0x0ff5, 0x9693, 0x0085,
    0x8dd5, 0x9693, 0x0105, 0x8dd5, 0xb761, 0x9693, 0x0027, 0x0297,
    0x0000, 0x9696, 0x8286, 0x80e7, 0xfa86, 0x8096, 0x17c1, 0x8f1d,
    0x963e, 0x74e3, 0xf8c3, 0xb7a5 ]

/-- The code region: the function's own parcels. -/
def dom : Dom :=
  if f.romFrame then (f.entry, 2 * f.romBody.size) :: f.romHelperDom
  else if f.linkedFill then [(f.entry, 168)] else [(f.origin, 2 * f.size)]

/-- The code region of the function and of every callee it calls (each callee's entry in the table
    holds its own full region). -/
def fullDom : Dom := f.dom ++ f.callees.flatMap (·.2.2)

/-- Parameters and entry values: never rebound. -/
def protectedVars : List Var := f.sig.params ++ f.regVar.map (·.2)

/-- (unit U18a) The address of a word field of a byte range: `base + off`. -/
def fieldAt (x : BytesCap) (fl : Field) : IExpr := x.base.add (.lit fl.off)

/-- (unit U18a) What a word field says of its position (the first half of `Cap.Field.holds`): its 4
    bytes lie inside the range, and they are 4-aligned. -/
def fieldPosFacts (x : BytesCap) (fl : Field) : List Constr :=
  [.le (.lit ((fl.off : Int) + 4)) x.len, .dvd 4 (fieldAt x fl)]

/-- (unit U18a) The `la` bytes from `a` and the `lb` bytes from `b` do not meet, as integers. -/
def apart (a la b lb : IExpr) : Constr := .or (.le (a.add la) b) (.le (b.add lb) a)

/-- What a borrowed byte capability says of its range (the validity of the capability): it
    starts at or above 0, has a length of at least 0, and ends inside the address space; and (unit
    U18a) where each of its word fields lies (`fieldPosFacts`). -/
def capFactsOf (b : Borrow) : List Constr :=
  match b.cap.kind with
  | .bytes x => [.le (.lit 0) x.base, .le (.lit 0) x.len, .le (x.base.add x.len) (.lit (2 ^ 32))] ++
      x.fields.flatMap (fieldPosFacts x)
  | .token _ => []

/-- (unit U15c) What the `in` clause of a kept register says (`in gp: int(c)`), as facts about the
    variable of the register's entry value: a word, equal to the clause's expression modulo 2^32. The
    entry type gives the register that variable, not the clause's expression (`initTy`); `succs`
    refuses every write to gp, so gp keeps that variable at every point. -/
def keptInFacts : List Constr :=
  f.sig.inRegs.flatMap fun p => match f.regVar.lookup p.1 with
    | some x => eqMod32 (.var x) p.2 :: wordFacts x
    | none => []

/-- The facts that hold at every point: the entry constraint, the borrowed capabilities' ranges, and
    (unit U15c) the `in` clauses of the kept registers. They mention parameters and the entry values
    of the kept registers only (which are never rebound). -/
def globFacts : List Constr := f.sig.pre :: (f.sig.borrow.flatMap capFactsOf ++ f.keptInFacts)

/-- The type as the entailment procedure reads it: the facts of the point and the global ones; no
    capabilities (their facts are `globFacts`), so the hypotheses of every query are exactly
    these facts. -/
def sty (S : Ty) : STy := { regs := [], facts := f.globFacts ++ S.facts, caps := [], certs := S.certs }

section
open Interval

def affineLe (bs : List Bound) (a b : IExpr) : Bool :=
  match evalLimit bs true (b.sub a) with
  | some lo => decide (0 ≤ lo)
  | none => false

/-- A separation query often follows from a single bound. Avoid distributing
    unrelated disjunctions in the full arithmetic context in this case. -/
def smallSeparation (S : Ty) : Constr → Bool
  | .or (.le a b) (.le c d) =>
    let bs := boundsOf (f.sty S).facts
    affineLe bs a b || affineLe bs c d ||
      f.sig.pre.conjuncts.any fun t =>
        let st : STy := { regs := [], facts := [t], caps := [], certs := S.certs }
        st.ent (.or (.le a b) (.le c d))
  | _ => false

end

/-- `Ψ ⊢ ψ`. -/
def ent (S : Ty) (ψ : Constr) : Bool := ψ.fold == .tt || f.smallSeparation S ψ || (f.sty S).ent ψ

/-- `a ≡ b (mod 2^32)` under Ψ. -/
def entEq (S : Ty) (a b : IExpr) : Bool := a.same b || f.ent S (eqMod32 a b)

def factSame (p q : Constr) : Bool :=
  p == q || match p, q with
  | .le a b, .le c d => (b.sub a).same (d.sub c)
  | _, _ => false

def sharedFacts : List Constr → List Constr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, q :: qs => sharedFacts (if factSame p q then ps else p :: ps) qs

def sameRegs (S t : Ty) : Bool :=
  decide (S.regs = t.regs) ||
  t.regs.all fun (r, e) => match S.reg r with
    | some actual => decide (actual = e) || actual.same e
    | none => false

def sameSlots (S t : Ty) : Bool :=
  decide (S.slots = t.slots) ||
  t.slots.all fun (off, e) => match S.slots.lookup off with
    | some actual => decide (actual = e) || actual.same e
    | none => false

def memorySub (S t : Ty) : Bool :=
  (!S.fieldsDropped || t.fieldsDropped) && (t.savedWord.isNone || t.savedWord == S.savedWord)

def subId (S t : Ty) : Bool :=
  sameRegs S t && sameSlots S t && sharedFacts t.facts S.facts &&
    memorySub S t

/-- `S ≤ θ S'`: every fact and register type of `S'` follows from `S`. -/
def sub (S : Ty) (θ : Subst) (S' : Ty) : Bool :=
  memorySub S S' &&
  ((θ.isEmpty && subId S S') ||
  (sharedFacts (if θ.isEmpty then S'.facts else S'.facts.map (·.subst θ)) S.facts ||
    S'.facts.all (fun p => f.ent S (p.subst θ))) &&
  S'.regs.all (fun (r, e') => match S.reg r with
    | some e => f.entEq S e (e'.subst θ)
    | none => false) &&
  S'.slots.all (fun (c, e') => match S.slots.lookup c with
    | some e => f.entEq S e (e'.subst θ)
    | none => false))

/-- The type at the entry, from the signature: the `in` registers other than the kept ones, and each
    kept register its entry value's variable (the `in` clause of a kept register is a fact,
    `keptInFacts`). -/
def initTy : Ty where
  regs := f.sig.inRegs.filter (fun p => (f.regVar.lookup p.1).isNone) ++
    f.regVar.map (fun p => (p.1, .var p.2))
  facts := []
  certs := f.entryCerts

/-! ### Loops -/

def loopAt (k : Nat) : Option Loop := f.loops.find? (·.head == k)

/-! ### Edges -/

/-- The facts of `S` contradict each other (unit U11): the negation of one of them follows, by the
    entailment procedure. No state has such a type, so an edge or a point with it is never taken.
    (The goal is `¬p`, not `ff`: the procedure keeps only the facts that share a variable with the
    goal, and `ff` has none.) The type `{facts := [.ff]}` that the record gives a dead point is one. -/
def dead (S : Ty) : Bool := S.facts.any fun p => f.ent S (.not p)

/-- (unit U16) The edge from `k` to `k'` enters a tail: `k'` is in one that `k` is not in. -/
def entersTail (k k' : Nat) : Bool := f.tails.any fun T => T.contains k' && !T.contains k

/-- (unit U16) The edge from `k` to `k'` leaves no tail: every tail holding `k` holds `k'`. -/
def tailsClosed (k k' : Nat) : Bool := f.tails.all fun T => !T.contains k || T.contains k'

def edgeOkWith (k : Option Nat) (S : Ty) (k' : Nat) (θ : Subst) (checkSub : Unit → Bool) : Bool :=
  let back := match k with | some k => decide (k' ≤ k) | none => false
  decide (k' < f.size) &&
  θ.all (fun p => !f.protectedVars.contains p.1 &&
    f.loops.all fun K =>
      (match k with
       | some k => !(inLoop K k && inLoop K k' && !(back && K.head == k'))
       | none => true) || !K.meas.vars.contains p.1) &&
  checkSub () &&
  (match k with | some k => f.tailsClosed k k' | none => true) &&
  (if back then
    (match k with | some k => f.entersTail k k' | none => false) ||
    match f.loopAt k', k with
    | some L, some k => inLoop L k && (f.sig.isPartial || f.ent S (.le (.lit 0) L.meas) &&
        f.ent S (.lt (L.meas.subst θ) L.meas))
    | _, _ => false
   else true)

/-- `edgeOk` along a path that may be taken: to a point of the function, binding no protected
    variable and, along an edge inside a loop (other than a backward one to its head), no variable
    of its measure, leaving no tail (U16); a backward edge (to an earlier or the same point) enters
    a tail (U16), or goes to the head of a loop holding its source and lowers the loop's
    non-negative measure; (unit U23b) in a `partial` function the measure is not asked for. -/
def edgeOk0 (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  f.edgeOkWith k S k' θ (fun _ => f.sub S θ S')

def edgeId (k : Option Nat) (S t : Ty) (k' : Nat) : Bool :=
  f.edgeOkWith k S k' [] (fun _ => subId S t)

/-- Check the edge from instruction `k` (or the entry, `k = none`) to `k'`, the type after the
    instruction being `S`: `edgeOk0`, or `S` is `dead` (a path never taken, U11: the target's type
    and the measure need not follow from it). -/
def edgeOk (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  f.edgeOk0 k S S' k' θ || (decide (k' < f.size) && f.dead S)

/-- The type as the instantiation heuristic reads it (`STy` keeps `0` as the zero register, as `Ty`
    does). -/
def heur (S : Ty) : STy := { regs := S.regs, facts := S.facts }

def edgeSubst (k : Option Nat) (S t : Ty) (k' : Nat) : Subst :=
  let back := match k with | some j => decide (k' ≤ j) | none => false
  let sv := (heur S).vars
  let changed := t.regs.filterMap fun (r, e') =>
    match e'.asVar with
    | some y => if S.reg r == some e' then none else some y
    | none => none
  let bindable (x : Var) : Bool := !f.protectedVars.contains x &&
    f.loops.all fun K =>
      (match k with
       | some j => !(inLoop K j && inLoop K k' && !(back && K.head == k'))
       | none => true) || !K.meas.vars.contains x
  let nv := (if back then ((f.loopAt k').map (·.vars)).getD [] else []) ++
    ((heur t).vars.filter (fun x => !sv.contains x)).eraseDups ++
    (changed.filter bindable).eraseDups
  (heur S).instantiate (heur t) nv

def edgeRename (S t : Ty) : Option Subst :=
  t.regs.findSome? fun (r, e) => do
    let y ← e.asVar
    let actual ← S.reg r
    let x ← actual.asVar
    if x == y then none else some [(y, actual)]

-- When two register parameters change, try the full substitution before
-- asking arithmetic to prove facts with one parameter still unbound.
def simpleRename (S t : Ty) (θ : Subst) : Bool :=
  t.regs.all fun (r, e) =>
    match e.asVar with
    | none => true
    | some y => θ.any (·.1 == y) || S.reg r == some e

/-- Check the edge; heuristic substitutions are re-checked by the edge rules. -/
def edge (k : Option Nat) (S : Ty) (k' : Nat) : Bool :=
  match f.tyAt k' with
  | none => false
  | some t =>
    f.edgeId k S t k' ||
    (edgeRename S t).any (fun θ => simpleRename S t θ && f.edgeOk0 k S t k' θ) ||
    f.edgeOk k S t k' (f.edgeSubst k S t k') ||
    (edgeRename S t).any (fun θ => f.edgeOk0 k S t k' θ)

/-! ### The rules -/

/-- A fresh variable for the instruction at a point of type `S`. -/
def freshAt (S : Ty) : Var := max f.fresh (S.maxVar + 1)

/-- The index of the parcel at `pcOf k + off`, if it is one of the function's. -/
def target (k : Nat) (off : Word) : Option Nat :=
  let t := f.pcOf k + off
  let j := (t - f.origin).toNat / 2
  if f.pcOf j = t ∧ j < f.size then some j else none

/-- A load of `w` bytes at `e` stays inside a borrowed byte capability and is aligned to its width
    (the machine gets stuck on a misaligned one). The capability's range lies in the address space
    by `globFacts`. -/
def loadOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  (f.sig.borrow.any fun b => match b.cap.kind with
    | .bytes x => f.ent S (.le x.base e) && f.ent S (.le (e.add (.lit w)) (x.base.add x.len))
    | .token _ => false) &&
  (w == 1 || f.ent S (.dvd w e))

/-- A store of `w` bytes at `e` stays inside a borrowed read-write byte capability and is aligned
    to its width. If `drop` is false, it also misses the capability's word fields. Separation
    keeps a store in this read-write capability away from fields of the other capabilities. -/
def storeOk (S : Ty) (e : IExpr) (w : Nat) (drop : Bool := false) : Bool :=
  (f.sig.borrow.any fun b => match b.cap.kind with
    | .bytes x => x.mode == .rw && f.ent S (.le x.base e) &&
        f.ent S (.le (e.add (.lit w)) (x.base.add x.len)) &&
        (drop || x.fields.all fun fl => f.ent S (apart e (.lit w) (fieldAt x fl) (.lit 4)))
    | .token _ => false) &&
  (w == 1 || f.ent S (.dvd w e))

/-- A load of `w` bytes at `e` is a word of the peripheral window (unit U14b,
    docs/rv32/u14-periph-design.md): `w` is 4 (`lw`), the four bytes from `e` lie in
    `[0x60000000, 0x600D0000)` (`ioWindow`), and `e` is 4-aligned (the machine gets stuck on a
    misaligned one). Every block of the window may be read, `ioDeny` too. The word read is any word
    (`Perm.Havoc` makes the window arbitrary after every step), so the rule gives a fresh unknown. -/
def ioLoadOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  w == 4 && f.ent S (.le (.lit 0x60000000) e) && f.ent S (.le (e.add (.lit 4)) (.lit 0x600D0000)) &&
  f.ent S (.dvd 4 e)

/-- A store of `w` bytes at `e` is a word of the peripheral window that a store may write (unit U14c,
    docs/rv32/u14-periph-design.md): a word of the window as `ioLoadOk` asks, and the four bytes lie
    in no block of `ioDeny` (`RV32/Step.lean`, the table the theorem states): for each block
    `[b, b + n)`, `e + 4 ≤ b` or `b + n ≤ e`. The value written is not recorded (`Perm.Havoc` makes
    the window arbitrary after every step), and no slot or fact changes: the window is apart from
    the stack region and from every borrowed range (`Sig.Pre`). The deny queries come last, so a
    store that is not a word of the window does not ask them. -/
def ioStoreOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  f.ioLoadOk S e w && ioDeny.all fun r =>
    f.ent S (.or (.le (e.add (.lit 4)) (.lit r.base.toNat)) (.le (.lit (r.base.toNat + r.size)) e))

/-- The variable of the entry sp. -/
def spVar : Option Var := f.regVar.lookup Reg.sp

/-- What is known of the entry sp `sp₀`: in the address space, 16-aligned (`Entry`), at least `stack`
    (`Sig.Pre`). They are read by the queries of a stack access only (`stackOk`), and `stack_facts`
    (RV32/Sound/Stack.lean) shows them. -/
def spFacts : List Constr :=
  match f.spVar with
  | some x => [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32)), .dvd 16 (.var x),
               .le (.lit f.sig.stack) (.var x)]
  | none => []

/-- `e` is `sp₀ + c`, syntactically: every term is on sp₀'s variable, the coefficients sum to 1. -/
def offOf (e : IExpr) : Option Int :=
  f.spVar.bind fun x =>
    if e.terms.all (fun t => t.2 == x) && (e.terms.map (·.1)).sum == 1 then some e.const else none

/-- A load or store of `w` bytes at `e` is in the stack region, `[sp₀ − stack, sp₀)`, not below the
    current sp (whose type is `es`, never below `sp₀ − stack`) and aligned to its width. -/
def stackOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  match f.spVar, S.reg Reg.sp with
  | some x, some es =>
    let S1 := S.addFacts f.spFacts
    f.ent S1 (.le ((IExpr.var x).add (.lit (-(f.sig.stack : Int)))) es) &&
    f.ent S1 (.le es e) && f.ent S1 (.le (e.add (.lit w)) (.var x)) &&
    (w == 1 || f.ent S1 (.dvd w e))
  | _, _ => false

open Interval in
def bounds (S : Ty) : List Bound := boundsOf (S.facts ++ f.globFacts)

section
open Interval

def apartFast (bs : List Bound) (a la b lb : IExpr) : Bool :=
  affineLe bs (a.add la) b || affineLe bs (b.add lb) a

def borrowFast (bs : List Bound) (e : IExpr) (w : Nat) (store : Bool) (drop : Bool := false) : Bool :=
  (f.sig.borrow.any fun b => match b.cap.kind with
    | .bytes x =>
      (!store || x.mode == .rw) && affineLe bs x.base e &&
        affineLe bs (e.add (.lit w)) (x.base.add x.len) &&
        (!store || drop || x.fields.all fun fl => apartFast bs e (.lit w) (fieldAt x fl) (.lit 4))
    | .token _ => false) && (w == 1 || dvdFast bs w e)

def stackFast (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  match S.reg Reg.sp, f.offOf e with
  | some es, some c =>
    match f.offOf es with
    | some s => decide (-(f.sig.stack : Int) ≤ s ∧ s ≤ c ∧ c + w ≤ 0 ∧ 0 < w ∧
        (w : Int) ∣ c) && decide (w ∣ 16)
    | none => false
  | _, _ => false

def ioFast (bs : List Bound) (e : IExpr) (w : Nat) (store : Bool) : Bool :=
  w == 4 && (match interval bs e with
    | none => false
    | some (lo, hi) =>
      decide (0x60000000 ≤ lo ∧ hi + 4 ≤ 0x600D0000) &&
      dvdFast bs 4 e &&
      (!store || ioDeny.all fun r =>
        decide (hi + 4 ≤ (r.base.toNat : Int) ∨ (r.base.toNat : Int) + r.size ≤ lo)))

end

inductive Access where
  | borrow | stack | io

def firstAccess (borrow stack io : Unit → Bool) : Option Access :=
  if borrow () then some .borrow
  else if stack () then some .stack
  else if io () then some .io
  else none

/-- Keep field values whenever the original store checks suffice. A borrowed store may use the
    relaxed rule when the signature has no exit fields, after which field inference is disabled. -/
def dropsFields (bs : List Interval.Bound) (S : Ty) (e : IExpr) (w : Nat) (store : Bool) : Bool :=
  store && (S.fieldsDropped ||
    (f.sig.borrow.all (fun b => b.outFields.isEmpty) &&
      !f.borrowFast bs e w true && !f.storeOk S e w))

def rememberWord (S : Ty) (e : IExpr) (w : Nat) (r : Reg) : Option (IExpr × IExpr) :=
  if w = 4 then
    (S.reg r).bind fun v =>
      if v.vars.all f.sig.params.contains && f.sig.borrow.any (fun b => match b.cap.kind with
        | .bytes x => x.mode == .rw && x.fields.any fun fl => decide (e = fieldAt x fl)
        | _ => false) then some (e, v) else none
  else none

def access (bs : List Interval.Bound) (S : Ty) (e : IExpr) (w : Nat) (store : Bool) : Option Access :=
  let drop := f.dropsFields bs S e w store
  (firstAccess (fun _ => f.borrowFast bs e w store drop) (fun _ => f.stackFast S e w)
    (fun _ => ioFast bs e w store)).orElse fun _ =>
      firstAccess (fun _ => if store then f.storeOk S e w drop else f.loadOk S e w)
        (fun _ => f.stackOk S e w)
        (fun _ => if store then f.ioStoreOk S e w else f.ioLoadOk S e w)

/-- The slots after a store of `w` bytes of `v` at `e` in the stack: the overlapped ones go; a 4-byte
    store at a known offset becomes a slot. An unknown offset forgets them all. -/
def slotsAfter (S : Ty) (e : IExpr) (w : Nat) (v : Option IExpr) : List (Int × IExpr) :=
  match f.offOf e with
  | some c =>
    let kept := S.slots.filter fun p => decide (p.1 + 4 ≤ c) || decide (c + w ≤ p.1)
    match v with
    | some v => if w = 4 then (c, v) :: kept else kept
    | none => kept
  | none => []

/-- The type of the slot a 4-byte load at `e` reads, if it is one. -/
def slotTy (S : Ty) (e : IExpr) : Option IExpr := (f.offOf e).bind fun c => S.slots.lookup c

/-- The type after writing `rd` by `form`: the form's type, and the facts about the fresh
    variable it may use. -/
def writeTy (S : Ty) (rd : Reg) (form : Form) : Ty :=
  let r := form.tyx S (f.freshAt S)
  (S.setReg rd r.1).addFacts r.2

/-- (unit U18a) The type of the word a 4-byte load at `e` reads from a borrowed range, if `e` is,
    modulo 2^32, the address of a word field of a borrowed capability: the field's expression.
    The entry values are available until a store may overwrite a field. -/
def entryFieldTy (S : Ty) (e : IExpr) : Option IExpr :=
  if S.fieldsDropped then none else
  f.sig.borrow.findSome? fun b => match b.cap.kind with
    | .bytes x => x.fields.findSome? fun fl => if f.entEq S e (fieldAt x fl) then some fl.ty else none
    | .token _ => none

def fieldTy (S : Ty) (e : IExpr) : Option IExpr :=
  if S.fieldsDropped then
    S.savedWord.bind fun p => if e = p.1 then some p.2 else none
  else f.entryFieldTy S e

/-- Byte offsets where an unsigned load fits inside an aligned word field. -/
def fieldLoadOffsets : LdOp → List Nat
  | .lbu => [0, 1, 2, 3]
  | .lhu => [0, 2]
  | _ => []

/-- Recover the little-endian slice of a constant word field under the existing load access check. -/
def narrowFieldTy (S : Ty) (op : LdOp) (e : IExpr) : Option IExpr :=
  (fieldLoadOffsets op).findSome? fun (i : Nat) => do
    let c ← litOf (f.fieldTy S (e.sub (.lit i)))
    some (.lit (Int.ofNat ((c % 2 ^ 32).toNat / 256 ^ i % 256 ^ op.width)))

def fieldLoadTy (S : Ty) (op : LdOp) (e : IExpr) : Option IExpr :=
  if op == .lw then f.fieldTy S e else f.narrowFieldTy S op e

/-- The type after a load into `rd`, using the exact loaded value when available. -/
def loadTyOf (S : Ty) (op : LdOp) (rd : Reg) (v : Option IExpr) : Ty :=
  match op, v with
  | .lw, some v | .lbu, some v | .lhu, some v => S.setReg rd v
  | _, _ => f.writeTy S rd .any

/-- The type after a load from the stack into `rd`: the slot's type for a 4-byte load of a slot,
    otherwise an unknown word. -/
def loadTy (S : Ty) (op : LdOp) (rd : Reg) (e : IExpr) : Ty :=
  f.loadTyOf S op rd (if op == .lw then f.slotTy S e else none)

end Fn

/-! ### Calls -/

/-- The regions `D` and `E` are apart: their ranges do not wrap and no range of one meets one of
    the other. -/
def Dom.apart (D E : Dom) : Bool :=
  D.all fun r => E.all fun q =>
    decide (r.1.toNat + r.2 ≤ 2 ^ 32) && decide (q.1.toNat + q.2 ≤ 2 ^ 32) &&
      (decide (r.1.toNat + r.2 ≤ q.1.toNat) || decide (q.1.toNat + q.2 ≤ r.1.toNat))

/-- (unit U15b) A borrow of a global variable, as a callee may have one: a constant-range capability
    (`Cap.constRange`: unguarded, base and length numbers) of bytes without fields on entry or exit,
    not on the heap, at least one byte long and inside the address space. The result is its byte
    range. -/
def globCap (b : Borrow) : Option BytesCap :=
  if Cap.constRange b.cap && b.outFields.isEmpty then
    match b.cap.kind with
    | .bytes x =>
      if !x.heap && x.fields.isEmpty && decide (0 ≤ x.base.const) && decide (0 < x.len.const) &&
          decide (x.base.const + x.len.const ≤ 2 ^ 32) then some x else none
    | .token _ => none
  else none

/-- Two global variables of a callee's signature may be lent together (its `Separated`): both
    read-only, or apart. -/
def globApart (b b' : Borrow) : Bool :=
  match globCap b, globCap b' with
  | some x, some y =>
    (x.mode == .ro && y.mode == .ro) || decide (x.base.const + x.len.const ≤ y.base.const) ||
      decide (y.base.const + y.len.const ≤ x.base.const)
  | _, _ => false

/-- (unit U22a, docs/rv32/u22-callee-cap-design.md (L1)) A borrow a callee may be lent from an
    argument borrow of its caller: an unguarded byte range that is not a constant range (a global
    variable is `globCap`), not on the heap, and with at most word fields. Writable loans
    require empty exit fields. Read-only loans may also preserve their entry fields. -/
def lendCap (b : Borrow) : Option BytesCap :=
  if b.cap.guard == .tt && !Cap.constRange b.cap then
    match b.cap.kind with
    | .bytes x =>
      if !x.heap && (b.outFields.isEmpty || b.outFields == x.fields) &&
          (x.fields.isEmpty || ((x.mode == .ro || b.outFields.isEmpty) && x.fields.all fun fl => !fl.byte)) then
        some x
      else none
    | .token _ => none
  else none

/-- (unit U15b) The caller's borrow `b'` covers the callee's `b`: both are global variables
    (`globCap`), `b'` is read-write if `b` is, and `b`'s range lies inside `b'`'s. -/
def coversCap (b' b : Borrow) : Bool :=
  match globCap b', globCap b with
  | some x', some x =>
    (x'.mode == .rw || x.mode == .ro) && decide (x'.base.const ≤ x.base.const) &&
      decide (x.base.const + x.len.const ≤ x'.base.const + x'.len.const)
  | _, _ => false

/-- The shape of a callee's signature that a call can use: its only capabilities are borrowed global
    variables (`globCap`, unit U15b) and (unit U22a) ranges a caller may lend (`lendCap`), `in`
    registers other than ra (which the call overwrites) over its parameters, and every
    variable of the entry and exit constraints and of the `out` registers in scope. Whether the
    borrows may be lent together is decided at the call (`Fn.lendOk`). -/
def calleeSigOk (g : Sig) : Bool :=
  g.borrow.all (fun b => (globCap b).isSome || (lendCap b).isSome) &&
  g.take.isEmpty && g.give.isEmpty &&
  (g.inRegs.all fun p => p.1 != Reg.ra && p.2.vars.all g.params.contains) &&
  g.pre.vars.all g.params.contains &&
  (g.outRegs.all fun p => p.2.vars.all fun y => g.params.contains y || g.outVars.contains y) &&
  g.post.vars.all (fun y => g.params.contains y || g.outVars.contains y) &&
  decide g.outVars.Nodup && decide g.params.Nodup &&
  (g.outVars.all fun y => !g.params.contains y)

/-- The value of the callee's parameter `y`: the type of the register that its `in` clause gives as
    `int(y)`. (Not trusted: `callAfter` checks the entry conditions under the result.) -/
def callInst0 (S : Ty) (g : Sig) (y : Var) : Option IExpr :=
  match g.inRegs.find? (fun p => p.2.asVar == some y) with
  | some (r, _) => S.reg r
  | none => none

/-- The values `v` gives the parameters `ys`, if every one has one. -/
def instBy (v : Var → Option IExpr) : List Var → Option Subst
  | [] => some []
  | y :: ys =>
    match v y with
    | some e => (instBy v ys).map ((y, e) :: ·)
    | none => none

namespace Fn
variable (f : Fn)

/-- (unit U22b, docs/rv32/u22-callee-cap-design.md (L2)) The value of the callee's parameter `y` that
    no `in` register gives: this function's field (`fieldTy`) at the address of a word field of the
    callee whose type is `int(y)`, the callee's base read under `θ0`, the values the `in` registers
    give; or (unit U22c) the slot there. Not trusted: `fieldsLent` and `stackFieldsLent` check every
    field of the callee against this function's. -/
def fieldInst (S : Ty) (g : Sig) (θ0 : Subst) (y : Var) : Option IExpr :=
  g.borrow.findSome? fun b => match b.cap.kind with
    | .bytes x => x.fields.findSome? fun fl =>
        if fl.ty.asVar == some y then
          match f.entryFieldTy S ((x.base.subst θ0).add (.lit fl.off)) with
          | some v => some v
          | none => f.slotTy S ((x.base.subst θ0).add (.lit fl.off))
        else none
    | .token _ => none

/-- The values of the callee's parameters: a register's type (`callInst0`), or (unit U22b) a field
    of this function (`fieldInst`). Not trusted. -/
def callInst (S : Ty) (g : Sig) : Option Subst :=
  let θ0 := g.params.filterMap fun y => (callInst0 S g y).map ((y, ·))
  instBy (fun y => match callInst0 S g y with
    | some e => some e
    | none => f.fieldInst S g θ0 y) g.params

/-- (unit U22a) This function's borrow `b'` covers the range `[B, B + L)` (a callee's lent range,
    instantiated): `b'` is not a constant range (a global variable is not lent, design question 3),
    it is read-write if `rw` is asked, and `B' ≤ B`, `0 ≤ L` and `B + L ≤ B' + L'` follow. -/
def lendsFrom (S : Ty) (B L : IExpr) (rw : Bool) (b' : Borrow) : Bool :=
  !Cap.constRange b'.cap && match b'.cap.kind with
    | .bytes y => (y.mode == .rw || !rw) && f.ent S (.le y.base B) && f.ent S (.le (.lit 0) L) &&
        f.ent S (.le (B.add L) (y.base.add y.len))
    | .token _ => false

/-- (unit U22a) The range `[B, B + L)` misses every constant range of the signature (its global
    variables, whose bytes may change after every step), by the facts. -/
def missesGlobs (S : Ty) (B L : IExpr) : Bool :=
  f.sig.borrow.all fun g' => !Cap.constRange g'.cap || match g'.cap.kind with
    | .bytes z => f.ent S (apart B L z.base z.len)
    | .token _ => false

/-- (unit U22b) The range `[B, B + L)` misses the 4 bytes of every word field of this function's
    borrows, by the facts: a callee that may write it leaves the fields as they are. -/
def missesFields (S : Ty) (B L : IExpr) : Bool :=
  f.sig.borrow.all fun b => match b.cap.kind with
    | .bytes y => y.fields.all fun fl => f.ent S (apart B L (fieldAt y fl) (.lit 4))
    | .token _ => true

/-- (unit U22b, (L2)) Each field of the range `x` lent to the callee, instantiated by θ, holds where
    this function's fields do: it is a word field, its 4 bytes lie inside the range and are
    4-aligned, and at its address this function has a field (`fieldTy`) whose type is the callee
    field's, modulo 2^32. A range without fields asks nothing. -/
def fieldsLent (S : Ty) (θ : Subst) (x : BytesCap) : Bool :=
  x.fields.all fun fl =>
    !fl.byte && f.ent S (.le (.lit ((fl.off : Int) + 4)) (x.len.subst θ)) &&
      f.ent S (.dvd 4 ((x.base.subst θ).add (.lit fl.off))) &&
      match f.fieldTy S ((x.base.subst θ).add (.lit fl.off)) with
      | some v => f.entEq S v (fl.ty.subst θ)
      | none => false

/-- (unit U22c, docs/rv32/u22-callee-cap-design.md (L3)) The range `[B, B + L)` as a range of this
    function's stack, `[sp₀ + c, sp₀ + c + n)`: `B` is `sp₀ + c` (`offOf`), `L` the number `n`, and sp
    at the point is `sp₀ + d` with `-stack ≤ d ≤ c`, `0 ≤ n` and `c + n ≤ 0`. The range then lies in
    the stack region at or above sp, so off the stack region of a callee called there. Numbers only,
    no query. -/
def stackRange (S : Ty) (B L : IExpr) : Option (Int × Int) :=
  match f.offOf B, (S.reg Reg.sp).bind f.offOf with
  | some c, some d =>
    if L.terms.isEmpty && decide (-(f.sig.stack : Int) ≤ d) && decide (d ≤ c) && decide (0 ≤ L.const) &&
        decide (c + L.const ≤ 0) then some (c, L.const) else none
  | _, _ => none

/-- (unit U22c) Each field of the range `x` lent from the stack at `sp₀ + c`, `n` bytes long, holds
    where this function's slots do: it is a word field, its 4 bytes lie inside the range, `c + off` is
    a multiple of 4 (sp₀ is a multiple of 16), and the slot at `c + off` has the field's type modulo
    2^32. -/
def stackFieldsLent (S : Ty) (θ : Subst) (x : BytesCap) (c n : Int) : Bool :=
  x.fields.all fun fl =>
    !fl.byte && decide ((fl.off : Int) + 4 ≤ n) && decide ((c + fl.off) % 4 = 0) &&
      match S.slots.lookup (c + fl.off) with
      | some v => f.entEq S v (fl.ty.subst θ)
      | none => false

/-- (unit U22c) The callee's range `x`, instantiated by θ, is lent from this function's stack
    (`stackRange`, `stackFieldsLent`). -/
def lendsStack (S : Ty) (θ : Subst) (x : BytesCap) : Bool :=
  match f.stackRange S (x.base.subst θ) (x.len.subst θ) with
  | some (c, n) => f.stackFieldsLent S θ x c n
  | none => false

/-- A borrow whose instantiated range lies in the caller's live stack at a normal call. -/
def stackBorrow (S : Ty) (θ : Subst) (stk : Bool) (b : Borrow) : Bool :=
  match lendCap b with
  | some x => stk && (f.stackRange S (x.base.subst θ) (x.len.subst θ)).isSome
  | none => false

/-- Two borrows may be lent together if their modes or ranges allow it. The caller's entry contract
    separates its live stack from every covered global and argument borrow. -/
def lendApart (S : Ty) (θ : Subst) (stk : Bool) (b b' : Borrow) : Bool :=
  match globCap b, globCap b' with
  | some _, some _ => globApart b b'
  | _, _ =>
    (!f.stackBorrow S θ stk b && f.stackBorrow S θ stk b') ||
    (!f.stackBorrow S θ stk b' && f.stackBorrow S θ stk b) ||
    match b.cap.kind, b'.cap.kind with
    | .bytes x, .bytes y => (x.mode == .ro && y.mode == .ro) ||
        f.ent S (apart (x.base.subst θ) (x.len.subst θ) (y.base.subst θ) (y.len.subst θ))
    | _, _ => false

/-- Every two borrows of the list may be lent together (`lendApart`). -/
def lendSep (S : Ty) (θ : Subst) (stk : Bool) : List Borrow → Bool
  | [] => true
  | b :: bs => bs.all (f.lendApart S θ stk b) && lendSep S θ stk bs

/-- At an ordinary or tail call, forget all field values if an argument loan may write a field.
    A stack loan is already separate. No promised exit field may be lost. -/
def callDrops (S : Ty) (θ : Subst) (g : Sig) : Bool :=
  f.sig.borrow.all (fun b => b.outFields.isEmpty) &&
  g.borrow.any fun b => match lendCap b with
    | some x => x.mode == .rw && !f.stackBorrow S θ true b &&
        !f.missesFields S (x.base.subst θ) (x.len.subst θ)
    | none => false

/-- What a call at a point of type `S` lends the callee `g`, whose parameters θ instantiates: each
    global variable it borrows is covered by one this function borrows (`coversCap`, unit U15b: the
    callee touches only bytes this function already treats as shared); (unit U22a) each range it
    may be lent (`lendCap`) lies inside an argument borrow of this function of the same or a
    stronger mode (`lendsFrom`) and misses this function's global variables (`missesGlobs`); (unit
    U22b) a range lent read-write misses the fields or the return forgets them (U127), and the
    fields of a lent range are this function's (`fieldsLent`); or (unit U22c), at a call
    (`stk`), the range is lent from this function's stack (`lendsStack`); and its borrows may be lent
    together (`lendSep`). -/
def lendOk (S : Ty) (θ : Subst) (g : Sig) (stk : Bool) : Bool :=
  (g.borrow.all fun b =>
    match globCap b, lendCap b with
    | some _, _ => f.sig.borrow.any fun b' => coversCap b' b
    | none, some x =>
      (f.sig.borrow.any (f.lendsFrom S (x.base.subst θ) (x.len.subst θ) (x.mode == .rw)) &&
        f.missesGlobs S (x.base.subst θ) (x.len.subst θ) &&
        (x.mode == .ro || f.missesFields S (x.base.subst θ) (x.len.subst θ) || f.callDrops S θ g) &&
        f.fieldsLent S θ x) ||
      (stk && f.lendsStack S θ x)
    | none, none => false) &&
  f.lendSep S θ stk g.borrow

/-- The entry stack and each global range are disjoint, as required by the caller's signature. -/
def stackGlobalFacts : List Constr :=
  match f.spVar with
  | some v =>
    if f.sig.stack = 0 then [] else
      f.sig.borrow.filterMap fun b => (globCap b).map fun x =>
        apart ((IExpr.var v).add (.lit (-(f.sig.stack : Int)))) (.lit f.sig.stack)
          (.lit x.base.const) (.lit x.len.const)
  | none => []

/-- Nonempty, fixed-size argument borrows are also outside the caller stack. -/
def stackArgFacts : List Constr :=
  match f.spVar with
  | none => []
  | some v =>
    if f.sig.stack = 0 then [] else
      f.sig.borrow.filterMap fun b => (lendCap b).bind fun x =>
        if x.len.terms.isEmpty && decide (0 < x.len.const) then
          some (apart ((IExpr.var v).add (.lit (-(f.sig.stack : Int)))) (.lit f.sig.stack)
            x.base x.len)
        else none

/-- Try each conjunct with at most one stack/global separation before the full
    query. Expanding all the independent disjunctions at once can exhaust the kernel. -/
def smallPre (f : Fn) (S : Ty) : Constr → Bool
  | .and p q => f.smallPre S p && f.smallPre S q
  | p => f.ent (S.addFacts f.spFacts) p ||
      (f.stackGlobalFacts ++ f.stackArgFacts).any fun r => f.ent (S.addFacts (f.spFacts ++ [r])) p

def callPre (S : Ty) (p : Constr) : Bool :=
  (!(f.stackGlobalFacts ++ f.stackArgFacts).isEmpty && f.smallPre S p) ||
    f.ent (S.addFacts (f.spFacts ++ f.stackGlobalFacts)) p

/-- The address a call instruction at point `k`, of a function whose type there is `S`, goes to:
    `jal`'s, or `jalr`'s when the register is a known constant. -/
def callTarget (k : Nat) (S : Ty) : Instr → Option Word
  | .jal _ off => some (f.pcOf k + off.signExtend 32)
  | .jalr _ rs1 off =>
    (S.reg rs1).bind fun e =>
      if e.terms.isEmpty then some ((BitVec.ofInt 32 e.const + off.signExtend 32) &&& ~~~1) else none
  | _ => none

/-- The stack at a call: the sp is 16-aligned, not above `sp₀`, and the callee's stack
    (`g.stack` bytes below it) lies inside this function's. -/
def callStackOk (S : Ty) (g : Sig) : Bool :=
  match f.spVar, S.reg Reg.sp with
  | some x, some es =>
    let S1 := S.addFacts f.spFacts
    f.ent S1 (.le (((IExpr.var x).add (.lit (-(f.sig.stack : Int)))).add (.lit g.stack)) es) &&
    f.ent S1 (.le es (.var x)) && f.ent S1 (.dvd 16 es)
  | _, _ => false

/-- (unit U22c) The slot `p` survives a call that lends `g` its borrows: it misses every range lent
    read-write from the stack (`stackRange`), as numbers. A range lent read-write from an argument
    borrow is off the stack. -/
def keptSlot (S : Ty) (θ : Subst) (g : Sig) (p : Int × IExpr) : Bool :=
  g.borrow.all fun b => match lendCap b with
    | some x => x.mode == .ro ||
        match f.stackRange S (x.base.subst θ) (x.len.subst θ) with
        | some (c, n) => decide (p.1 + 4 ≤ c) || decide (c + n ≤ p.1)
        | none => true
    | none => true

/-- The type after a call returns: the callee's `out` registers have its types (its `out` variables
    renamed to fresh ones), sp, gp, tp and s0 to s11 keep theirs, no other register is typed; the
    callee's exit constraint is a fact; the slots stay (the callee does not touch the stack above
    the sp it was called with), except (unit U22c) those a range lent read-write from the stack meets
    (`keptSlot`). -/
def afterCall (S : Ty) (g : Sig) (θ : Subst) (forget : Bool := false) : Ty :=
  let x := f.freshAt S
  let ρ : Subst := θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))
  { regs := g.outRegs.map (fun p => (p.1, p.2.subst ρ)) ++ S.regs.filter (fun p => preservedRegs.contains p.1)
    facts := g.post.subst ρ :: S.facts
    certs := S.certs
    slots := S.slots.filter (f.keptSlot S θ g)
    fieldsDropped := S.fieldsDropped || forget }

/-- Fixed helper regions with the same physical end share their ROM suffix. -/
def romShared (a b : Word × Nat) : Bool :=
  a.2 != 0 && a.2 == 2 * (romHelper a.1).size &&
    b.2 != 0 && b.2 == 2 * (romHelper b.1).size &&
    a.1.toNat + a.2 == b.1.toNat + b.2

/-- Keep the caller body and both possible return PCs outside the callee domain. -/
def callDomOk (k : Nat) (t : Word) (Dg : Dom) : Bool :=
  Dom.apart f.dom Dg ||
    (f.romFrame && Dom.apart [(f.entry, 2 * f.romBody.size)] Dg &&
      decide (¬ f.dom.mem t) && decide (Dg.mem t) &&
      f.romHelperDom.all (fun a => Dg.all fun b => Dom.apart [a] [b] || romShared a b) &&
      decide (¬ Dg.mem (f.pcOf (k + 1))) && decide (¬ Dg.mem (f.pcOf (k + 2))))

/-- With no retained word after field loss, only field-free byte
    borrows can be requested. Coverage and exit checks still apply. -/
def fieldFree (g : Sig) : Bool :=
  g.borrow.all fun b => match b.cap.kind with
    | .bytes x => x.fields.isEmpty
    | _ => false

/-- The type after the call instruction `i` at point `k` of type `S`, if the call is allowed: the
    target is a callee of the table, at an even address, whose domain passes `callDomOk`,
    the callee's signature has the shape of `calleeSigOk` and this function lends it its borrows
    (`lendOk`), its `in` registers have the types it asks for, its entry constraint follows, and
    the stack fits (`callStackOk`). -/
def callAfter (k : Nat) (S : Ty) (i : Instr) : Option Ty :=
  match f.callTarget k S i with
  | none => none
  | some t =>
    match f.callees.lookup t with
    | none => none
    | some (g, Dg) =>
      if S.fieldsDropped && S.savedWord.isNone && !fieldFree g then none else
      match f.callInst S g with
      | none => none
      | some θ =>
        if calleeSigOk g && f.lendOk S θ g true && decide (t.toNat % 2 = 0) && f.callDomOk k t Dg &&
            (g.inRegs.all fun p => match S.reg p.1 with
              | some e => f.entEq S e (p.2.subst θ)
              | none => false) &&
            f.callPre S (g.pre.subst θ) && f.callStackOk S g then
          some (f.afterCall S g θ (f.callDrops S θ g))
        else none

end Fn

namespace Fn
variable (f : Fn)

open Interval in
def fieldTyFast (bs : List Bound) (S : Ty) (e : IExpr) : Option IExpr :=
  if S.fieldsDropped then none else
  f.sig.borrow.findSome? fun b => match b.cap.kind with
    | .bytes x => x.fields.findSome? fun fl =>
      let field := fieldAt x fl
      if e.same field || interval bs (e.sub field) == some (0, 0) then some fl.ty else none
    | .token _ => none

def borrowChoice (bs : List Interval.Bound) (S : Ty) (next : Nat)
    (op : LdOp) (rd : Reg) (e : IExpr) (accept : Nat × Ty → Bool) : Option (Option IExpr) :=
  let ok := fun v => accept (next, f.loadTyOf S op rd v)
  if op == .lw then
    let fast := f.fieldTyFast bs S e
    if fast.isSome && ok fast then some fast
    else if ok none then some none
    else
      let slow := f.fieldTy S e
      if slow.isSome && slow != fast && ok slow then some slow else none
  else if ok none then some none
  else
    let narrow := f.narrowFieldTy S op e
    if narrow.isSome && ok narrow then some narrow else none

inductive Plan where
  | borrow (next : Nat) (op : LdOp) (rd : Reg) (addr : IExpr)
  | plain (outs : List (Nat × Ty))

/-- Two internal edges for a fixed ESP32-C61 ROM save helper: enter it with the link in t0,
    then resume at the second instruction once t0 is known to hold that link. -/
def romFrameSucc (k : Nat) (S : Ty) (d : Decoded) : Option (Nat × Ty) :=
  if f.start = 0 ∧ f.romFrame = true then
    match d.instr with
    | .jal rd off =>
      if rd = 5 ∧ k = 0 ∧ d.len = 4 ∧ f.pcOf k + off.signExtend 32 = f.romSave then
        (f.target k (off.signExtend 32)).map fun j => (j, S.setReg 5 (.lit (f.entry + 4).toNat))
      else none
    | .jalr rd rs off =>
      if rd = 0 ∧ rs = 5 ∧ off = 0 ∧ f.pcOf k = f.romSave + BitVec.ofNat 32 (2 * ((romHelper f.romSave).size - 1)) ∧
          litOf (S.reg 5) = some ((f.entry + 4).toNat : Int) then some (2, S)
      else none
    | _ => none
  else none

/-- A finite cover of the register expression, retaining the stride of a single
    variable multiplied by a constant. Bound enumeration before constructing the list. -/
def jumpValues (bs : List Interval.Bound) (e : IExpr) : Option (List Int) :=
  match e.terms with
  | [] => some [e.const]
  | [(a, x)] => do
    let (lo, hi) ← Interval.interval bs (.var x)
    if lo ≤ hi ∧ hi - lo < 16 then
      some ((List.range (hi - lo + 1).toNat).map fun (n : Nat) => e.const + a * (lo + (n : Int)))
    else none
  | _ => none

/-- A non-linking indirect jump whose possible destinations all belong to this function.
    Like direct jumps, every destination must subsequently pass the edge check. -/
def indirectJumpSuccs (bs : List Interval.Bound) (k : Nat) (S : Ty) : Instr → Option (List (Nat × Ty))
  | .jalr rd rs off => do
    if rd ≠ 0 then none else
      let e ← S.reg rs
      let values ← jumpValues bs e
      values.mapM fun v =>
        let target := (BitVec.ofInt 32 v + off.signExtend 32) &&& ~~~1
        (f.target k (target - f.pcOf k)).map fun j => (j, S)
  | _ => none

/-- ESP-IDF interrupt handlers use the current gp to address globals. Reject every write to gp. -/
def plan (bs : List Interval.Bound) (k : Nat) (S : Ty) (d : Decoded) : Option Plan :=
  if d.instr.effect.writesGp then none else
  match d.instr.effect with
  | .write rd form =>
    if rd = Reg.sp then
      -- sp is only written with `sp₀ + d`, `-stack ≤ d ≤ 0`; the slots below the new sp go
      match form.ty S with
      | some e =>
        match f.offOf e with
        | some c =>
          if decide (-(f.sig.stack : Int) ≤ c ∧ c ≤ 0) then
            some (.plain [(k + d.len / 2, { S.setReg rd e with slots := S.slots.filter fun p => decide (c ≤ p.1) })])
          else none
        | none => none
      | none => none
    else some (.plain [(k + d.len / 2, f.writeTy S rd form)])
  | .branch op rs1 rs2 off =>
    (f.target k off).map fun j =>
      let p := brFacts S op rs1 rs2
      .plain [(j, S.addFacts p.1), (k + d.len / 2, S.addFacts p.2)]
  | .jump off => (f.target k off).map fun j => .plain [(j, S)]
  | .load op rd rs1 off =>
    match S.reg rs1 with
    | some a =>
      let e := a.add (.lit off.toInt)
      let next := k + d.len / 2
      if rd = Reg.sp then none else
      match f.access bs S e op.width false with
      | some .borrow => some (.borrow next op rd e)
      | some .stack => some (.plain [(next, f.loadTy S op rd e)])
      | some .io => some (.plain [(next, f.writeTy S rd .any)])
      | none => none
    | none => none
  | .store op rs1 rs2 off =>
    match S.reg rs1 with
    | some a =>
      let e := a.add (.lit off.toInt)
      let next := k + d.len / 2
      match f.access bs S e op.width true with
      | some .borrow => some (.plain [(next, { S with fieldsDropped := S.fieldsDropped || f.dropsFields bs S e op.width true, savedWord := f.rememberWord S e op.width rs2 })])
      | some .io => some (.plain [(next, { S with savedWord := none })])
      | some .stack => some (.plain [(next, { S with slots := f.slotsAfter S e op.width (S.reg rs2) })])
      | none => none
    | none => none
  | .call => (f.callAfter k S d.instr).map fun S' => .plain [(k + d.len / 2, S')]
  | .auipc rd imm =>
    if rd = Reg.sp then none
    else some (.plain [(k + d.len / 2, S.setReg rd (.lit ((f.pcOf k + imm.setWidth 32 <<< 12).toNat)))])
  | .ret => none
  | .reject =>
    match f.romFrameSucc k S d with
    | some p => some (.plain [p])
    | none => (f.indirectJumpSuccs bs k S d.instr).map .plain

def succsUsing (bs : List Interval.Bound) (k : Nat) (S : Ty) (d : Decoded)
    (field : Nat → LdOp → Reg → IExpr → Option IExpr) : Option (List (Nat × Ty)) :=
  (f.plan bs k S d).map fun
    | .borrow next op rd e => [(next, f.loadTyOf S op rd (field next op rd e))]
    | .plain outs => outs

/-- The instruction's successors with their types before checking edges. -/
def succs (k : Nat) (S : Ty) (d : Decoded) : Option (List (Nat × Ty)) :=
  f.succsUsing (f.bounds S) k S d (fun _ op _ e => f.fieldLoadTy S op e)

def succsChecked (k : Nat) (S : Ty) (d : Decoded) (accept : Nat × Ty → Bool) :
    Option (List (Nat × Ty)) :=
  let bs := f.bounds S
  match f.plan bs k S d with
  | none => none
  | some (.plain outs) => if outs.all accept then some outs else none
  | some (.borrow next op rd e) =>
    (f.borrowChoice bs S next op rd e accept).map fun v => [(next, f.loadTyOf S op rd v)]

/-- The exit, as the instantiation heuristic reads it. -/
def outHeur : STy := { regs := f.sig.outRegs, facts := [f.sig.post] }

/-- The kept registers (ra, sp, gp, tp, s0 to s11) hold their entry values. -/
def keptOk (S : Ty) : Bool :=
  f.regVar.all (fun (r, x) => match S.reg r with
    | some e => f.entEq S e (.var x)
    | none => false)

/-- The exit: the `out` registers and the exit constraint hold under an instantiation of the `out`
    variables. -/
def exitOk (S : Ty) : Bool :=
  let θ := (heur S).instantiate f.outHeur f.sig.outVars
  θ.all (fun p => f.sig.outVars.contains p.1) &&
  f.sig.outRegs.all (fun (r, e) => match S.reg r with
    | some v => f.entEq S v (e.subst θ)
    | none => false) &&
  f.ent S (f.sig.post.subst θ) && (!S.fieldsDropped || f.sig.borrow.all (fun b => b.outFields.isEmpty))

/-- The return check: the kept registers hold their entry values, and the exit holds. -/
def retOk (S : Ty) : Bool := f.keptOk S && f.exitOk S

/-- A tail call (unit U12, docs/rv32/u12-tail.md): `jal x0` or `jalr x0` to a callee of the table,
    which returns to this function's caller. At the jump the kept registers hold their entry values
    (`keptOk`: the frame is torn down, ra and the callee-saved registers are restored, sp is `sp₀`),
    the callee's `in` registers and entry constraint hold and its borrows are lent (`lendOk`) as at
    a call, but (unit U22c) not from the stack, whose frame is gone at the jump; its stack fits in
    this function's, and this function's exit follows from the callee's: `exitOk` of the type after
    the callee returns (`afterCall`; no slots, since the stack below `sp₀` is the callee's). -/
def tailOk (k : Nat) (S : Ty) (i : Instr) : Bool :=
  (match i with
   | .jal rd _ => decide (rd = 0)
   | .jalr rd _ _ => decide (rd = 0)
   | _ => false) &&
  match f.callTarget k S i with
  | none => false
  | some t =>
    match f.callees.lookup t with
    | none => false
    | some (g, _) =>
      if S.fieldsDropped && S.savedWord.isNone && !fieldFree g then false else
      match f.callInst S g with
      | none => false
      | some θ =>
        calleeSigOk g && f.lendOk S θ g false && decide (t.toNat % 2 = 0) && decide (g.stack ≤ f.sig.stack) &&
          (g.inRegs.all fun p => match S.reg p.1 with
            | some e => f.entEq S e (p.2.subst θ)
            | none => false) &&
          f.ent S (g.pre.subst θ) && f.keptOk S &&
          f.exitOk (f.afterCall { S with slots := [] } g θ (f.callDrops S θ g))

/-- (unit U20b, docs/rv32/u20-noreturn-design.md) A call or jump to a stop: `jal` or `jalr` that
    links ra or nothing, to a known address (`callTarget`) of `stops`, even, outside the function's
    full region. The path ends there: the run leaves the region at the stop's entry, which
    `Spec.DoneOrStop` allows. Nothing is asked of the registers, the stack or the arguments. -/
def stopOk (k : Nat) (S : Ty) (i : Instr) : Bool :=
  (match i with
   | .jal rd _ => decide (rd = 0 ∨ rd = Reg.ra)
   | .jalr rd _ _ => decide (rd = 0 ∨ rd = Reg.ra)
   | _ => false) &&
  match f.callTarget k S i with
  | none => false
  | some t => f.stops.contains t && decide (t.toNat % 2 = 0) && !decide (f.fullDom.mem t)

/-- Only the twelve-byte prefix at +0x46 has a second return context. -/
def fillSucc (k : Nat) (S : Ty) (d : Decoded) : Option (Nat × Ty) :=
  if f.linkedFill then
    if k = 75 ∧ d.instr = .jalr 1 13 0xfa8 ∧ d.len = 4 ∧
        litOf (S.reg 13) = some 0x4003682c then
      some (0x80000023, S.setReg 1 (.lit 0x40036828))
    else if k = 0x8000003b ∧ d.instr = .jalr 0 1 0 ∧ litOf (S.reg 1) = some 0x40036828 then
      some (77, S)
    else none
  else none

/-- Check instruction `d` at point `k`, of type `S`. -/
def ruleAt (k : Nat) (S : Ty) (d : Decoded) : Bool :=
  match d.instr.effect with
  | .ret => f.retOk S
  | _ => (f.succsChecked k S d (fun (k', S') => f.edge (some k) S' k')).isSome

/-- Check the instruction at point `k` of the image. A point is a parcel index from the origin; the
    image may be larger than the function. The instruction passes its rule, or is a tail call
    (`tailOk`, U12), or a call or jump to a stop (`stopOk`, U20b). A point whose type is `dead` is
    never reached, and its instruction is accepted whatever it is (U11: a call to a function that
    does not return, behind a branch that the facts rule out). -/
def instrAt (c : Code) (k : Nat) (S : Ty) : Bool :=
    (match c.fetch (f.pcOf k) with
     | some d => (match f.fillSucc k S d with
          | some (j, U) => f.edge (some k) U j
          | none => f.ruleAt k S d) || f.tailOk k S d.instr || f.stopOk k S d.instr
     | none => false) || f.dead S

def instr (c : Code) (k : Nat) : Bool :=
  match f.tyAt k with
  | none => true
  | some S => f.instrAt c k S

/-- Check each stored type directly. For the canonical dead type, try the same
    contradiction check before evaluating the instruction and its successors. -/
def checkPoint (c : Code) (k : Nat) (S : Ty) : Bool :=
  (S.facts == [.ff] && f.dead S) || f.instrAt c k S

/-! ### Structure -/

/-- A borrow of the profile: an unguarded byte range, read-only or read-write, not on the heap, over
    parameters, and (unit U18a) with word fields over parameters that hold at every point: the exit
    fields are none or the entry ones, and a constant range (a global variable, whose bytes may change
    at any moment) has none. -/
def borrowOk (σ : Sig) (b : Borrow) : Bool :=
  b.cap.guard == .tt &&
  match b.cap.kind with
  | .bytes x => !x.heap && (b.outFields.isEmpty || b.outFields == x.fields) &&
      (x.fields.isEmpty || !Cap.constRange b.cap) &&
      (x.fields.all fun fl => !fl.byte && fl.ty.vars.all σ.params.contains) &&
      x.base.vars.all σ.params.contains && x.len.vars.all σ.params.contains
  | .token _ => false

/-- (unit U18a) The 4 bytes of every word field miss the range of every constant-range capability of
    the signature (a global variable, whose bytes may change after every step), by the facts of every
    point (`globFacts`). -/
def fieldsOk : Bool :=
  f.sig.borrow.all fun b => match b.cap.kind with
    | .bytes x => x.fields.all fun fl => f.sig.borrow.all fun g =>
        !Cap.constRange g.cap || match g.cap.kind with
          | .bytes y => f.ent { regs := [], facts := [] } (apart (fieldAt x fl) (.lit 4) y.base y.len)
          | .token _ => false
    | .token _ => true

/-- The signature stays inside this profile: only byte ranges borrowed, nothing taken or given,
    and every variable in scope. (Unit U23b) It may be `partial`. -/
def sigOk : Bool :=
  let σ := f.sig
  σ.borrow.all (borrowOk σ) && σ.take.isEmpty && σ.give.isEmpty &&
  (σ.inRegs.all fun p => p.2.vars.all σ.params.contains) &&
  σ.pre.vars.all σ.params.contains &&
  (σ.outRegs.all fun p => p.2.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  σ.post.vars.all (fun y => σ.params.contains y || σ.outVars.contains y) &&
  decide σ.outVars.Nodup && (σ.outVars.all fun y => !σ.params.contains y)

/-- The conditions on the record and the entry: variables apart and below `fresh`, the kept
    registers, loops in range and nested or apart, an even entry (so that every point is
    2-aligned), a size in range, and typed points in the code region for the ROM frame.
    An interior entry requires a partial signature and a contiguous non-ROM-frame region. -/
def structOk : Bool :=
  f.sigOk &&
  f.regVar.map (·.1) == keptRegs &&
  decide f.protectedVars.Nodup &&
  (f.protectedVars.all (· < f.fresh)) &&
  (f.sig.outVars.all fun y => !f.protectedVars.contains y) &&
  (f.loops.all fun L => decide (L.head ≤ L.last) && decide (L.last < f.size) &&
     L.meas.vars.all (· < f.fresh)) &&
  -- loops in the order of their heads, each apart from or inside the ones before it
  decide (f.loops.Pairwise fun K L => K.head < L.head ∧ (K.last < L.head ∨ L.last ≤ K.last)) &&
  decide (f.entry.toNat % 2 = 0) && (f.linkedFill || decide (2 * f.size < 2 ^ 32)) &&
  (f.start == 0 || (f.sig.isPartial && !f.romFrame)) &&
  (!(f.romFrame || f.linkedFill) || f.types.all fun p => decide (f.dom.mem (f.pcOf p.1)))

/-- The parcel indices at which the instructions of the function start, found by decoding from
    parcel 0 (`fuel` parcels at most). A zero padding parcel has no type point, so
    neither the entry edge nor any live successor may enter it. Return `none`
    if any other parcel does not decode, an instruction would
    run past `size`, or the decoding does not end exactly at `size`. -/
def starts (c : Code) : Nat → Nat → Option (List Nat)
  | 0, k => if k = f.size then some [] else none
  | fuel + 1, k =>
    if k = f.size then some [] else
    match c.fetch (f.pcOf k) with
    | some d => if k + d.len / 2 ≤ f.size then (starts c fuel (k + d.len / 2)).map (k :: ·) else none
    | none =>
      if c.segs.any (fun g =>
          let off := (f.pcOf k - g.base).toNat
          off % 2 == 0 && g.halves[off / 2]? == some 0)
      then starts c fuel (k + 1)
      else none

/-- The recorded points are exactly the starts of the decoded instructions, so no branch can land in
    the middle of a 32-bit instruction. -/
def pointsOk (c : Code) : Bool :=
  let points := f.types.map (·.1)
  if f.romFrame then
    -- The proof image may join matching ROM fragments. Match the complete bytes
    -- of each local region, then decode only up to that region's end.
    let hasParcels := fun (base : Word) (hs : Array Half) => c.segs.any fun g =>
      let delta := base.toNat - g.base.toNat
      let offset := delta / 2
      decide (g.base.toNat ≤ base.toNat) && delta % 2 == 0 &&
        g.halves.extract offset (offset + hs.size) == hs
    let helperStarts := fun (base : Word) =>
      let hs := romHelper base
      let first := (base - f.entry).toNat / 2
      let part := { f with size := first + hs.size }
      if hasParcels base hs then part.starts c hs.size first else none
    let body := { f with size := f.romBody.size }
    hasParcels f.entry f.romBody &&
      (do
        let ks ← body.starts c body.size 0
        let save ← helperStarts f.romSave
        let restore ← helperStarts f.romRestore
        return ks ++ save ++ restore) == some points
  else if f.linkedFill then
    let body := { f with size := 84 }
    c.segs.any (fun g =>
      let delta := (f.entry - g.base).toNat
      delta % 2 == 0 && g.halves.extract (delta / 2) (delta / 2 + 84) == fillBytes) &&
    (body.starts c 84 0).map (fun ks =>
      ks ++ (List.range 13).map (fun i => 0x80000023 + 2*i)) == some points
  else f.starts c f.size 0 == some points

/-- The whole function. -/
def check (c : Code) : Bool :=
  f.structOk && f.fieldsOk && f.pointsOk c && f.edge none f.initTy f.start &&
    f.types.all (fun p => f.checkPoint c p.1 p.2)

end Fn

/-! ### A closed set of functions -/

/-- A set with assumed callees that may stop (units U9c, U20b, U20c): every function is accepted on
    the image `c`; its stops are apart from its full region; and every callee in its table is one of
    the functions after it (same entry, same signature, and the callee's full region), so the
    callers come first and a call never goes back to a caller or to itself, or one of the assumed
    entries `A` (same entry, signature and region), whose contract is not decided here:
    `Prog.soundASStop` states it as a hypothesis. A callee's stops (a function's `Fn.stops`, an
    assumed entry's list) are among the caller's, so a caller of a callee that may stop may stop
    too. (Units U23b, U23c) A callee in a table is `partial` only if the function is. Each function
    then meets its signature or reaches one of its stops, on its full region, a `partial` one without
    termination (RV32/Sound/Prog.lean). The assumed callees' bytes are segments of `c`, and nothing is checked
    of them. -/
def Prog.okAS (c : Code) (A : List (Word × Typed.Sig × Dom × List Word)) : List Fn → Bool
  | [] => true
  | f :: fs =>
    f.check c && f.stops.all (fun t => !f.fullDom.mem t) &&
    (f.callees.all fun p => (f.sig.isPartial || !p.2.1.isPartial) &&
      ((fs.any fun f' => f'.entry == p.1 && f'.sig == p.2.1 && f'.fullDom == p.2.2 &&
        f'.stops.all f.stops.contains) ||
      (A.any fun a => a.1 == p.1 && a.2.1 == p.2.1 && a.2.2.1 == p.2.2 &&
        a.2.2.2.all f.stops.contains))) &&
    Prog.okAS c A fs

/-- A closed set: `Prog.okAS` with nothing assumed. Each function meets its signature on its full
    region (`Prog.sound`, RV32/Sound/Prog.lean), or, with stops (unit U20b), meets it or reaches one
    of them (`Prog.soundStop`); a callee's stops are among its caller's (unit U20c). -/
def Prog.ok (c : Code) (fs : List Fn) : Bool := Prog.okAS c [] fs

/-- A set with assumed callees (unit U9c): `Prog.okAS` with assumed callees that have no stops.
    `Prog.soundA` states their contract (`Meets`) as a hypothesis. -/
def Prog.okA (c : Code) (A : List (Word × Typed.Sig × Dom)) (fs : List Fn) : Bool :=
  Prog.okAS c (A.map fun a => (a.1, a.2.1, a.2.2, [])) fs

end NoCompiler.RV32
