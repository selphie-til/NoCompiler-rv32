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
  borrowed ranges are the signature's and never change (they have no fields, so a store cannot
  change what a capability says), so what they say of the address space is a global fact
  (`Fn.globFacts`, with the entry constraint) that every entailment reads.
* `Fn`: the record. The points are parcel indices, `pcOf k = entry + 2k` (so a function may start at
  an address that is 2 mod 4, as nc_qmul does), `size` is the number of 16-bit parcels, and `types`
  has an entry for the first parcel of each instruction and for no other. `loops` are intervals of
  the points with a measure.
* `Instr.effect`: the rule table, one `Effect` per instruction of the profile; every instruction it
  does not name is rejected.

The profile: `addi`, `add` and `slli`, whose result the type tracks as a linear form; `srli`, `sltiu`,
`mul` and `mulh`, whose result is an unknown word; `lb`, `lbu`, `lh`, `lhu` and `lw`, whose result
is an unknown word and whose address must lie inside a borrowed byte range and be aligned
(`loadOk`); `sb`, `sh` and `sw`, whose address must lie inside a borrowed read-write byte range and
be aligned (`storeOk`) and which change no register; `beq`, `bne`, `blt`, `bge`, `bltu` and `bgeu` (the first two give facts); `jal x0`;
and the return `jalr x0, 0(ra)`. An edge goes forward, or backward to the head of a loop that holds
its source and lowers the loop's measure. No calls, and a signature that borrows byte ranges
(read-only or read-write, without fields) and takes and gives nothing.

The frame (U8): sp is only ever written with a value `sp₀ + d`, `-stack ≤ d ≤ 0` (`succs`). A load or
store whose address is in `[sp, sp₀)` (`stackOk`: sp is the register's type, not below `sp₀ - stack`)
is allowed (the machine allows nothing below the current sp, `Perm.stackAt`); a 4-byte store at a
known `sp₀ + c` records a slot, a 4-byte load at a slot gives the register the slot's type, raising sp
drops the slots below it, any other store overlapping a slot drops it. This is how a callee-saved
register is saved and restored. `retOk` is unchanged.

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
    an unknown word. `write_sound` (RV32/Sound/Rules.lean) says what each means of the word. -/
inductive Form
  /-- `rs1 + sext(imm)`. -/
  | addi (rs1 : Reg) (imm : BitVec 12)
  /-- `rs1 + rs2`. -/
  | add (rs1 rs2 : Reg)
  /-- `rs1 << sh`. -/
  | slli (rs1 : Reg) (sh : BitVec 5)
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
  /-- A load of `op.width` bytes, `rd := mem[rs1 + off]`, continuing at the next instruction. -/
  | load (op : LdOp) (rd rs1 : Reg) (off : BitVec 12)
  /-- A store of `op.width` bytes, `mem[rs1 + off] := rs2`, continuing at the next instruction. -/
  | store (op : StOp) (rs1 rs2 : Reg) (off : BitVec 12)
  /-- Outside the profile. -/
  | reject
  deriving DecidableEq, Repr

/-- The rule table. -/
def Instr.effect : Instr → Effect
  | .iop .addi rd rs1 imm => .write rd (.addi rs1 imm)
  | .rop .add rd rs1 rs2 => .write rd (.add rs1 rs2)
  | .shift .slli rd rs1 sh => .write rd (.slli rs1 sh)
  | .shift .srli rd _ _ => .write rd .any
  | .iop .sltiu rd _ _ => .write rd .any
  | .rop .mul rd _ _ => .write rd .any
  | .rop .mulh rd _ _ => .write rd .any
  | .branch op rs1 rs2 off => .branch op rs1 rs2 (off.signExtend 32)
  | .jal rd off => if rd = 0 then .jump (off.signExtend 32) else .reject
  | .jalr rd rs1 off => if rd = 0 ∧ rs1 = Reg.ra ∧ off = 0 then .ret else .reject
  | .load op rd rs1 off => .load op rd rs1 off
  | .store op rs1 rs2 off => .store op rs1 rs2 off
  | _ => .reject

/-- The type of the written value, if it is a linear form of types the point has. -/
def Form.ty (S : Ty) : Form → Option IExpr
  | .addi rs1 imm => (S.reg rs1).map fun a => a.add (.lit imm.toInt)
  | .add rs1 rs2 =>
    match S.reg rs1, S.reg rs2 with
    | some a, some b => some (a.add b)
    | _, _ => none
  | .slli rs1 sh => (S.reg rs1).map fun a => a.smul (2 ^ sh.toNat)
  | .any => none

/-- What a branch tells the two successors: `beq` and `bne` between registers whose types are
    known say that the two are, or are not, equal modulo 2^32. The others tell nothing. -/
def brFacts (S : Ty) (op : BrOp) (rs1 rs2 : Reg) : List Constr × List Constr :=
  match op, S.reg rs1, S.reg rs2 with
  | .beq, some a, some b => ([eqMod32 a b], [.not (eqMod32 a b)])
  | .bne, some a, some b => ([.not (eqMod32 a b)], [eqMod32 a b])
  | _, _, _ => ([], [])

/-! ## The function record -/

/-- What the checker needs about one function. -/
structure Fn where
  sig : Sig
  /-- Entry address (2-aligned) and the number of 16-bit parcels. -/
  entry : Word
  size : Nat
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
  deriving Repr

/-- Point `k` lies in the loop's interval. -/
def inLoop (L : Loop) (k : Nat) : Bool := decide (L.head ≤ k) && decide (k ≤ L.last)

/-- The registers the return check compares with their entry values. -/
def keptRegs : List Reg := Reg.ra :: preservedRegs

namespace Fn
variable (f : Fn)

def pcOf (k : Nat) : Word := f.entry + BitVec.ofNat 32 (2 * k)
def tyAt (k : Nat) : Option Ty := f.types.lookup k

/-- The code region: the function's own parcels. -/
def dom : Dom := [(f.entry, 2 * f.size)]

/-- Parameters and entry values: never rebound. -/
def protectedVars : List Var := f.sig.params ++ f.regVar.map (·.2)

/-- What a borrowed byte capability says of its range (the validity of the capability): it
    starts at or above 0, has a length of at least 0, and ends inside the address space. -/
def capFactsOf (b : Borrow) : List Constr :=
  match b.cap.kind with
  | .bytes x => [.le (.lit 0) x.base, .le (.lit 0) x.len, .le (x.base.add x.len) (.lit (2 ^ 32))]
  | .token _ => []

/-- The facts that hold at every point: the entry constraint and the borrowed capabilities' ranges.
    They mention parameters only (which are never rebound). -/
def globFacts : List Constr := f.sig.pre :: f.sig.borrow.flatMap capFactsOf

/-- The type as the entailment procedure reads it: the facts of the point and the global ones; no
    capabilities (their facts are `globFacts`), so the hypotheses of every query are exactly
    these facts. -/
def sty (S : Ty) : STy := { regs := [], facts := f.globFacts ++ S.facts, caps := [], certs := S.certs }

/-- `Ψ ⊢ ψ`. -/
def ent (S : Ty) (ψ : Constr) : Bool := (f.sty S).ent ψ

/-- `a ≡ b (mod 2^32)` under Ψ. -/
def entEq (S : Ty) (a b : IExpr) : Bool := a.same b || f.ent S (eqMod32 a b)

/-- `S ≤ θ S'`: every fact and register type of `S'` follows from `S`. -/
def sub (S : Ty) (θ : Subst) (S' : Ty) : Bool :=
  S'.facts.all (fun p => f.ent S (p.subst θ)) &&
  S'.regs.all (fun (r, e') => match S.reg r with
    | some e => f.entEq S e (e'.subst θ)
    | none => false) &&
  S'.slots.all (fun (c, e') => match S.slots.lookup c with
    | some e => f.entEq S e (e'.subst θ)
    | none => false)

/-- The type at the entry, from the signature. -/
def initTy : Ty where
  regs := f.sig.inRegs ++ f.regVar.map (fun p => (p.1, .var p.2))
  facts := []
  certs := f.entryCerts

/-! ### Loops -/

def loopAt (k : Nat) : Option Loop := f.loops.find? (·.head == k)

/-! ### Edges -/

/-- Check the edge from instruction `k` (or the entry, `k = none`) to `k'`, the type after the
    instruction being `S`: to a point of the function, binding no protected variable and, along an
    edge inside a loop (other than a backward one to its head), no variable of its measure; a
    backward edge (to an earlier or the same point) goes to the head of a loop holding its source
    and lowers the loop's non-negative measure. -/
def edgeOk (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  let back := match k with | some k => decide (k' ≤ k) | none => false
  decide (k' < f.size) &&
  θ.all (fun p => !f.protectedVars.contains p.1 &&
    f.loops.all fun K =>
      (match k with
       | some k => !(inLoop K k && inLoop K k' && !(back && K.head == k'))
       | none => true) || !K.meas.vars.contains p.1) &&
  f.sub S θ S' &&
  (if back then
    match f.loopAt k', k with
    | some L, some k => inLoop L k && f.ent S (.le (.lit 0) L.meas) &&
        f.ent S (.lt (L.meas.subst θ) L.meas)
    | _, _ => false
   else true)

/-- The type as the instantiation heuristic reads it (`STy` keeps `0` as the zero register, as `Ty`
    does). -/
def heur (S : Ty) : STy := { regs := S.regs, facts := S.facts }

/-- Check the edge; the instantiation is found heuristically (untrusted, `edgeOk` re-checks). A
    target without a recorded type is rejected. -/
def edge (k : Option Nat) (S : Ty) (k' : Nat) : Bool :=
  match f.tyAt k' with
  | none => false
  | some S' =>
    let back := match k with | some k => decide (k' ≤ k) | none => false
    let sv := (heur S).vars
    -- a register whose type is a bare variable that the source does not have there
    let changed := S'.regs.filterMap fun (r, e') =>
      match e'.asVar with
      | some y => if S.reg r == some e' then none else some y
      | none => none
    let bindable (x : Var) : Bool := !f.protectedVars.contains x &&
      f.loops.all fun K =>
        (match k with
         | some k => !(inLoop K k && inLoop K k' && !(back && K.head == k'))
         | none => true) || !K.meas.vars.contains x
    -- a backward edge rebinds the variables of the loop head
    let nv := (if back then ((f.loopAt k').map (·.vars)).getD [] else []) ++
      ((heur S').vars.filter (fun x => !sv.contains x)).eraseDups ++
      (changed.filter bindable).eraseDups
    f.edgeOk k S S' k' ((heur S).instantiate (heur S') nv)

/-! ### The rules -/

/-- A fresh variable for the instruction at a point of type `S`. -/
def freshAt (S : Ty) : Var := max f.fresh (S.maxVar + 1)

/-- The index of the parcel at `pcOf k + off`, if it is one of the function's. -/
def target (k : Nat) (off : Word) : Option Nat :=
  let t := f.pcOf k + off
  let j := (t - f.entry).toNat / 2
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
    to its width (the machine gets stuck on a misaligned one). The capability's range lies in the
    address space by `globFacts`. Nothing is recorded of the stored value: a borrowed range has no
    fields, so what a capability says does not depend on the bytes in it. -/
def storeOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  (f.sig.borrow.any fun b => match b.cap.kind with
    | .bytes x => x.mode == .rw && f.ent S (.le x.base e) &&
        f.ent S (.le (e.add (.lit w)) (x.base.add x.len))
    | .token _ => false) &&
  (w == 1 || f.ent S (.dvd w e))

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

/-- The type after writing `rd` by `form`. -/
def writeTy (S : Ty) (rd : Reg) (form : Form) : Ty :=
  match form.ty S with
  | some e => S.setReg rd e
  | none => S.setAny rd (f.freshAt S)

/-- The type after a load from the stack into `rd`: the slot's type for a 4-byte load of a slot,
    otherwise an unknown word. -/
def loadTy (S : Ty) (op : LdOp) (rd : Reg) (e : IExpr) : Ty :=
  match op, f.slotTy S e with
  | .lw, some v => S.setReg rd v
  | _, _ => f.writeTy S rd .any

/-- The successors of the instruction `d` at point `k` (type `S`) with the types after it; `none`
    rejects it. The next instruction is `d.len / 2` parcels on. -/
def succs (k : Nat) (S : Ty) (d : Decoded) : Option (List (Nat × Ty)) :=
  match d.instr.effect with
  | .write rd form =>
    if rd = Reg.sp then
      -- sp is only written with `sp₀ + d`, `-stack ≤ d ≤ 0`; the slots below the new sp go
      match form.ty S with
      | some e =>
        match f.offOf e with
        | some c =>
          if decide (-(f.sig.stack : Int) ≤ c ∧ c ≤ 0) then
            some [(k + d.len / 2, { S.setReg rd e with slots := S.slots.filter fun p => decide (c ≤ p.1) })]
          else none
        | none => none
      | none => none
    else some [(k + d.len / 2, f.writeTy S rd form)]
  | .branch op rs1 rs2 off =>
    (f.target k off).map fun j =>
      let p := brFacts S op rs1 rs2
      [(j, S.addFacts p.1), (k + d.len / 2, S.addFacts p.2)]
  | .jump off => (f.target k off).map fun j => [(j, S)]
  | .load op rd rs1 off =>
    match S.reg rs1 with
    | some a =>
      let e := a.add (.lit off.toInt)
      if rd = Reg.sp then none
      else if f.loadOk S e op.width then
        some [(k + d.len / 2, f.writeTy S rd .any)]
      else if f.stackOk S e op.width then some [(k + d.len / 2, f.loadTy S op rd e)]
      else none
    | none => none
  | .store op rs1 rs2 off =>
    match S.reg rs1 with
    | some a =>
      let e := a.add (.lit off.toInt)
      if f.storeOk S e op.width then some [(k + d.len / 2, S)]
      else if f.stackOk S e op.width then
        some [(k + d.len / 2, { S with slots := f.slotsAfter S e op.width (S.reg rs2) })]
      else none
    | none => none
  | .ret => none
  | .reject => none

/-- The exit, as the instantiation heuristic reads it. -/
def outHeur : STy := { regs := f.sig.outRegs, facts := [f.sig.post] }

/-- The return check: the kept registers hold their entry values, and the `out` registers and the
    exit constraint hold under an instantiation of the `out` variables. -/
def retOk (S : Ty) : Bool :=
  f.regVar.all (fun (r, x) => match S.reg r with
    | some e => f.entEq S e (.var x)
    | none => false) &&
  let θ := (heur S).instantiate f.outHeur f.sig.outVars
  θ.all (fun p => f.sig.outVars.contains p.1) &&
  f.sig.outRegs.all (fun (r, e) => match S.reg r with
    | some v => f.entEq S v (e.subst θ)
    | none => false) &&
  f.ent S (f.sig.post.subst θ)

/-- Check instruction `d` at point `k`, of type `S`. -/
def ruleAt (k : Nat) (S : Ty) (d : Decoded) : Bool :=
  match d.instr.effect with
  | .ret => f.retOk S
  | _ =>
    match f.succs k S d with
    | some outs => outs.all fun (k', S') => f.edge (some k) S' k'
    | none => false

/-- Check the instruction at point `k` of the image. A point is a parcel index from the entry; the
    image may be larger than the function. -/
def instr (c : Code) (k : Nat) : Bool :=
  match f.tyAt k with
  | none => true
  | some S =>
    match c.fetch (f.pcOf k) with
    | some d => f.ruleAt k S d
    | none => false

/-! ### Structure -/

/-- A borrow of the profile: an unguarded byte range, read-only or read-write, without fields (so
    its validity does not depend on the memory), not on the heap, over parameters. -/
def borrowOk (σ : Sig) (b : Borrow) : Bool :=
  b.cap.guard == .tt && b.outFields.isEmpty &&
  match b.cap.kind with
  | .bytes x => !x.heap && x.fields.isEmpty &&
      x.base.vars.all σ.params.contains && x.len.vars.all σ.params.contains
  | .token _ => false

/-- The signature stays inside this profile: only byte ranges borrowed, nothing taken or given,
    not `partial`, and every variable in scope. -/
def sigOk : Bool :=
  let σ := f.sig
  σ.borrow.all (borrowOk σ) && σ.take.isEmpty && σ.give.isEmpty && !σ.isPartial &&
  (σ.inRegs.all fun p => p.2.vars.all σ.params.contains) &&
  σ.pre.vars.all σ.params.contains &&
  (σ.outRegs.all fun p => p.2.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  σ.post.vars.all (fun y => σ.params.contains y || σ.outVars.contains y) &&
  decide σ.outVars.Nodup && (σ.outVars.all fun y => !σ.params.contains y)

/-- The conditions on the record and the entry: variables apart and below `fresh`, the kept
    registers, loops in range and nested or apart, an even entry (so that every point is
    2-aligned) and a size in range. -/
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
  decide (f.entry.toNat % 2 = 0) && decide (2 * f.size < 2 ^ 32)

/-- The parcel indices at which the instructions of the function start, found by decoding from
    parcel 0 (`fuel` parcels at most): `none` if a parcel does not decode, an instruction would
    run past `size`, or the decoding does not end exactly at `size`. -/
def starts (c : Code) : Nat → Nat → Option (List Nat)
  | 0, k => if k = f.size then some [] else none
  | fuel + 1, k =>
    if k = f.size then some [] else
    match c.fetch (f.pcOf k) with
    | some d => if k + d.len / 2 ≤ f.size then (starts c fuel (k + d.len / 2)).map (k :: ·) else none
    | none => none

/-- The recorded points are exactly the starts of the decoded instructions, so no branch can land in
    the middle of a 32-bit instruction. -/
def pointsOk (c : Code) : Bool := f.starts c f.size 0 == some (f.types.map (·.1))

/-- The whole function. -/
def check (c : Code) : Bool :=
  f.structOk && f.pointsOk c && f.edge none f.initTy 0 && (List.range f.size).all (f.instr c)

end Fn

end NoCompiler.RV32
