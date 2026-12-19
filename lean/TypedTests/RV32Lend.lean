import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Check

/-
A call lends a callee a range of an argument borrow (unit U22a, docs/rv32/u22-callee-cap-design.md
(L1)): the rule `Fn.lendOk` of the checker and `Prog.sound`, on hand-written parcels.

The callees (the annotation language, written out):

    fn zero4 [h]                 fn peek [h]
      in     a0: int(h)            in     a0: int(h)
      borrow h ↦ bytes[4] rw       borrow h ↦ bytes[4] ro
      where  4 ∣ h                 where  4 ∣ h
      stack  0                     stack  0

`zero4` is `sw zero, 0(a0)`, `ret`; `peek` is `c.lw a5, 0(a0)`, `ret`. The caller passes its own
argument on in a0:

    fn caller [p]
      in     a0: int(p)
      borrow p ↦ bytes[4] rw     (ro for `peek`)
      where  4 ∣ p
      stack  16

It is `addi sp, -16`, `c.swsp ra, 12(sp)`, `c.jal callee`, `c.lwsp ra, 12(sp)`, `c.addi sp, 16`,
`ret`; `tcaller` (`stack 0`) is the tail call `c.j callee` alone. Accepted: a read-write range lent
read-write, a read-only one lent read-only, one lent by a tail call, and one lent beside a global
variable that the entry constraint says it misses. Refused, each by one reason (`check = false`): a
lent range that may meet a global variable of the caller (read-write and read-only); a callee range
with a field that the caller does not have (read-write or read-only; TypedTests/RV32LendField.lean lends
fields, unit U22b); a range lent from a global variable (design question 3); a callee range
wider than the caller's; a read-write callee range from a read-only borrow; two callee ranges that
may overlap (one read-write, or both).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Lend
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

def p : IExpr := .var 0
def raV : IExpr := .var 2
def spV : IExpr := .var 3

/-- `sp₀ - 16`. -/
def m16 : IExpr := ⟨-16, [(1, 3)]⟩

/-- `borrow base ↦ bytes[n] m`, with `fields`. -/
def bw (base : IExpr) (n : Int) (m : Mode) (fields : List Field := []) : Borrow :=
  { cap := { kind := .bytes { base := base, len := .lit n, mode := m, fields := fields } },
    outFields := [] }

/-! ## The callees -/

def calleeSig (bs : List Borrow) : Sig :=
  { params := [0], inRegs := [(a0, p)], borrow := bs, pre := .dvd 4 p }

def zeroSig : Sig := calleeSig [bw p 4 .rw]
def peekSig : Sig := calleeSig [bw p 4 .ro]

/-- The entry type of a function with `in a0: int(p)`. -/
def E0 : Ty := ⟨(a0, p) :: keptTy, [], .search, [], false, none⟩

def zero4 : Fn :=
  { sig := zeroSig, entry := 0x42000040, size := 3, regVar := keptVars, types := [(0, E0), (2, E0)],
    fresh := 30 }

def peek : Fn :=
  { sig := peekSig, entry := 0x42000040, size := 2, regVar := keptVars, types := [(0, E0), (1, E0)],
    fresh := 30 }

/-! ## The callers -/

def callerSig (bs : List Borrow) (pre : Constr := .dvd 4 p) : Sig :=
  { params := [0], inRegs := [(a0, p)], borrow := bs, pre := pre, stack := 16 }

/-- The type after the call: the kept registers, the callee's exit constraint (`true`), the slot. -/
def callerTypes : List (Nat × Ty) :=
  let F1 := E0.setReg Reg.sp m16
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 : Ty := { regs := F2.regs.filter (fun q => preservedRegs.contains q.1), facts := [.tt],
                   certs := .search, slots := F2.slots }
  let F4 := F3.setReg Reg.ra raV
  let F5 := { F4.setReg Reg.sp spV with slots := [] }
  [(0, E0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5)]

def callerWith (sig : Sig) (callee : Sig) (n : Nat) : Fn :=
  { sig := sig, entry := 0x42000000, size := 6, regVar := keptVars, types := callerTypes, fresh := 30,
    callees := [(0x42000040, callee, [(0x42000040, n)])] }

def callerCode : Array Half := #[0x1141, 0xc606, 0x2835, 0x40b2, 0x0141, 0x8082]

def imgZero : Code := ⟨[⟨0x42000000, callerCode⟩, ⟨0x42000040, #[0x2023, 0x0005, 0x8082]⟩]⟩
def imgPeek : Code := ⟨[⟨0x42000000, callerCode⟩, ⟨0x42000040, #[0x411c, 0x8082]⟩]⟩
def imgTail : Code := ⟨[⟨0x42000000, #[0xa081]⟩, ⟨0x42000040, #[0x2023, 0x0005, 0x8082]⟩]⟩

example : imgZero.fetch 0x42000040 = some ⟨.store .sw 10 0 0, 4⟩ := by decide
example : imgPeek.fetch 0x42000040 = some ⟨.load .lw 15 10 0, 2⟩ := by decide
example : imgTail.fetch 0x42000000 = some ⟨.jal 0 64, 2⟩ := by decide

/-! ## Accepted -/

/-- A read-write range lent read-write. -/
def caller : Fn := callerWith (callerSig [bw p 4 .rw]) zeroSig 6

theorem prog_rw : Prog.ok imgZero [caller, zero4] = true := by decide +kernel

theorem caller_meets (T : TokEnv) :
    Meets imgZero caller.fullDom 0x42000000 T (callerSig [bw p 4 .rw]) :=
  Prog.sound imgZero T [caller, zero4] prog_rw caller (by simp)

/-- info: 'TypedTests.RV32Lend.caller_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms caller_meets

/-- A read-only range lent read-only. -/
def callerRo : Fn := callerWith (callerSig [bw p 4 .ro]) peekSig 4

theorem prog_ro : Prog.ok imgPeek [callerRo, peek] = true := by decide +kernel

theorem callerRo_meets (T : TokEnv) :
    MeetsStop imgPeek callerRo.fullDom 0x42000000 T (callerSig [bw p 4 .ro]) [] :=
  Prog.soundStop imgPeek T [callerRo, peek] prog_ro callerRo (by simp)

/-- info: 'TypedTests.RV32Lend.callerRo_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callerRo_meets

/-- A range lent by a tail call: `c.j zero4` with `p` in a0. -/
def tcallerSig : Sig := { params := [0], inRegs := [(a0, p)], borrow := [bw p 4 .rw], pre := .dvd 4 p }

def tcaller : Fn :=
  { sig := tcallerSig, entry := 0x42000000, size := 1, regVar := keptVars, types := [(0, E0)],
    fresh := 30, callees := [(0x42000040, zeroSig, [(0x42000040, 6)])] }

theorem prog_tail : Prog.ok imgTail [tcaller, zero4] = true := by decide +kernel

theorem tcaller_meets (T : TokEnv) : Meets imgTail tcaller.fullDom 0x42000000 T tcallerSig :=
  Prog.sound imgTail T [tcaller, zero4] prog_tail tcaller (by simp)

/-- The 4 bytes of a global variable at `0x40800000`. -/
def gRo : Borrow := bw (.lit 0x40800000) 4 .ro

/-- A range lent beside a global variable of the caller, which the entry constraint keeps apart. -/
example : (callerWith (callerSig [bw p 4 .rw, gRo]
    (.and (.dvd 4 p) (.or (.le (p.add (.lit 4)) (.lit 0x40800000)) (.le (.lit 0x40800004) p))))
    zeroSig 6).check imgZero = true := by decide +kernel

/-! ## Refused -/

/-- The lent range may meet the caller's global variable: nothing says it misses it. -/
example : (callerWith (callerSig [bw p 4 .rw, gRo]) zeroSig 6).check imgZero = false := by
  decide +kernel

/-- A read-only range that may meet the caller's global variable is refused too: the global's bytes
    may change after every step, and the callee reads the range as the caller's own. -/
example : (callerWith (callerSig [bw p 4 .ro, gRo]) peekSig 4).check imgPeek = false := by
  decide +kernel

/-- The callee's range has a field and is read-write: a read-write range with a field is not lent
    (unit U22b). -/
example : (callerWith (callerSig [bw p 4 .rw]) (calleeSig [bw p 4 .rw [{ off := 0, ty := p }]]) 6).check
    imgZero = false := by decide +kernel

/-- The callee's range has a field and is read-only: the caller has no field to lend it
    (TypedTests/RV32LendField.lean lends one, unit U22b). -/
example : (callerWith (callerSig [bw p 4 .ro]) (calleeSig [bw p 4 .ro [{ off := 0, ty := p }]]) 4).check
    imgPeek = false := by decide +kernel

/-- The range would be lent from a global variable (design question 3): `p` is its address. -/
example : (callerWith (callerSig [bw (.lit 0x40800000) 4 .rw] (.eq p (.lit 0x40800000))) zeroSig 6).check
    imgZero = false := by decide +kernel

/-- The callee's range is wider than the caller's. -/
example : (callerWith (callerSig [bw p 4 .rw]) (calleeSig [bw p 8 .rw]) 6).check imgZero = false := by
  decide +kernel

/-- A read-write callee range from a read-only borrow. -/
example : (callerWith (callerSig [bw p 4 .ro]) zeroSig 6).check imgZero = false := by decide +kernel

/-- Two callee ranges that may overlap, one read-write. -/
example : (callerWith (callerSig [bw p 8 .rw])
    (calleeSig [bw p 4 .rw, bw (p.add (.lit 2)) 4 .ro]) 6).check imgZero = false := by decide +kernel

/-- Two read-write callee ranges that may overlap. -/
example : (callerWith (callerSig [bw p 8 .rw])
    (calleeSig [bw p 4 .rw, bw (p.add (.lit 2)) 4 .rw]) 6).check imgZero = false := by decide +kernel

/-- The same two ranges apart are lent together. -/
example : (callerWith (callerSig [bw p 8 .rw])
    (calleeSig [bw p 4 .rw, bw (p.add (.lit 4)) 4 .ro]) 6).check imgZero = true := by decide +kernel

end TypedTests.RV32Lend
