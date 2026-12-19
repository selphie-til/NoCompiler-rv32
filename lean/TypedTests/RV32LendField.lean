import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Lend

/-
A call lends a callee a range with word fields (unit U22b, docs/rv32/u22-callee-cap-design.md (L2)):
the rules `Fn.callInst` (a parameter from a field of the caller, `Fn.fieldInst`), `Fn.fieldsLent` and
`Fn.missesFields` of the checker, and `Prog.sound`, on hand-written parcels.

The callees (the annotation language, written out):

    fn peekf [h, v]                      fn zeroHi [h]               fn zero8 [h]
      in     a0: int(h)                    in     a0: int(h)           in     a0: int(h)
      borrow h ↦ bytes[4] ro {0: int(v)}   borrow h+4 ↦ bytes[4] rw    borrow h ↦ bytes[8] rw
      where  4 ∣ h ∧ v ≤ 9                 where  4 ∣ h                where  4 ∣ h
      stack  0                             stack  0                    stack  0

`peekf` is `c.lw a5, 0(a0)`, `ret` (it reads its field); `zeroHi` and `zero8` are `sw zero, 4(a0)`,
`ret`. No `in` register gives `peekf`'s `v`: the call takes it from the caller's field at the address
of `peekf`'s field. The callers are those of TypedTests/RV32Lend.lean (a live call, or the tail call
`c.j callee`), with `in a0: int(p)` and a field `{0: int(q)}`.

Accepted: a field lent read-only by a call and by a tail call, its parameter from the caller's field;
a callee field of a number that the caller's field equals by the entry constraint; a read-write range
lent beside the caller's field. Refused, each by one reason (`check = false`): a callee field of
another value than the caller's; a callee parameter that no register and no field of the caller
gives (no field, or a field at another offset); a read-write range that meets the caller's field.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32LendField
open NoCompiler.RV32 TypedTests.RV32Check TypedTests.RV32Lend
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

def q : IExpr := .var 1

/-- The field `{off: int(e)}`. -/
def fld (off : Nat) (e : IExpr) : Field := { off := off, ty := e }

/-! ## The callees -/

/-- `borrow base ↦ bytes[n] ro` with `fields` on entry and on exit, as a signature without `->`
    writes it (`outFields` the entry fields). -/
def bwf (base : IExpr) (n : Int) (fields : List Field) : Borrow :=
  { cap := { kind := .bytes { base := base, len := .lit n, mode := .ro, fields := fields } },
    outFields := fields }

def peekfSig : Sig :=
  { params := [0, 1], inRegs := [(a0, p)], borrow := [bwf p 4 [fld 0 q]],
    pre := .and (.dvd 4 p) (.le q (.lit 9)) }

def peekf : Fn := { peek with sig := peekfSig }

def zeroHiSig : Sig := calleeSig [bw (p.add (.lit 4)) 4 .rw]
def zero8Sig : Sig := calleeSig [bw p 8 .rw]

def zeroHi : Fn :=
  { sig := zeroHiSig, entry := 0x42000040, size := 3, regVar := keptVars, types := [(0, E0), (2, E0)],
    fresh := 30 }

def zeroHiCode : Array Half := #[0x2223, 0x0005, 0x8082]

def imgHi : Code := ⟨[⟨0x42000000, callerCode⟩, ⟨0x42000040, zeroHiCode⟩]⟩
def imgTailPeek : Code := ⟨[⟨0x42000000, #[0xa081]⟩, ⟨0x42000040, #[0x411c, 0x8082]⟩]⟩

example : imgHi.fetch 0x42000040 = some ⟨.store .sw 10 0 4, 4⟩ := by decide

/-! ## The callers -/

/-- `in a0: int(p)`, the borrows, `where 4 ∣ p ∧ q ≤ 5` (or `pre`), `stack 16`. -/
def fsig (bs : List Borrow) (pre : Constr := .and (.dvd 4 p) (.le q (.lit 5))) : Sig :=
  { params := [0, 1], inRegs := [(a0, p)], borrow := bs, pre := pre, stack := 16 }

/-! ## Accepted -/

/-- A field lent read-only: `peekf`'s `v` is the caller's `q`, and `q ≤ 5` gives `v ≤ 9`. -/
def callerF : Fn := callerWith (fsig [bwf p 4 [fld 0 q]]) peekfSig 4

theorem prog_field : Prog.ok imgPeek [callerF, peekf] = true := by decide +kernel

theorem callerF_meets (T : TokEnv) :
    MeetsStop imgPeek callerF.fullDom 0x42000000 T (fsig [bwf p 4 [fld 0 q]]) [] :=
  Prog.soundStop imgPeek T [callerF, peekf] prog_field callerF (by simp)

/-- info: 'TypedTests.RV32LendField.callerF_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callerF_meets

/-- A field lent by a tail call, as a ROM table entry `__call_X` does. -/
def tsigF : Sig :=
  { params := [0, 1], inRegs := [(a0, p)], borrow := [bwf p 4 [fld 0 q]],
    pre := .and (.dvd 4 p) (.le q (.lit 5)) }

def tcallerF : Fn :=
  { sig := tsigF, entry := 0x42000000, size := 1, regVar := keptVars, types := [(0, E0)],
    fresh := 30, callees := [(0x42000040, peekfSig, [(0x42000040, 4)])] }

theorem prog_tail_field : Prog.ok imgTailPeek [tcallerF, peekf] = true := by decide +kernel

theorem tcallerF_meets (T : TokEnv) :
    MeetsStop imgTailPeek tcallerF.fullDom 0x42000000 T tsigF [] :=
  Prog.soundStop imgTailPeek T [tcallerF, peekf] prog_tail_field tcallerF (by simp)

/-- info: 'TypedTests.RV32LendField.tcallerF_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tcallerF_meets

/-- A callee field of a number: the caller's field `q` is 7 by the entry constraint. -/
def seven : Sig := calleeSig [bwf p 4 [fld 0 (.lit 7)]]

example : (callerWith (fsig [bw p 4 .ro [fld 0 q]] (.and (.dvd 4 p) (.eq q (.lit 7)))) seven 4).check
    imgPeek = true := by decide +kernel

/-- A read-write range lent beside the caller's field: `[p + 4, p + 8)` misses the word at `p`. -/
def callerHi : Fn := callerWith (fsig [bw p 8 .rw [fld 0 q]]) zeroHiSig 6

theorem prog_hi : Prog.ok imgHi [callerHi, zeroHi] = true := by decide +kernel

theorem callerHi_meets (T : TokEnv) :
    Meets imgHi callerHi.fullDom 0x42000000 T (fsig [bw p 8 .rw [fld 0 q]]) :=
  Prog.sound imgHi T [callerHi, zeroHi] prog_hi callerHi (by simp)

/-- info: 'TypedTests.RV32LendField.callerHi_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callerHi_meets

/-! ## Refused -/

/-- The callee's field is 7, the caller's is `q ≤ 5`: not the same word (`fieldsLent`). -/
example : (callerWith (fsig [bw p 4 .ro [fld 0 q]]) seven 4).check imgPeek = false := by
  decide +kernel

/-- The caller has no field at `p`: nothing gives `peekf`'s `v` (`callInst`). -/
example : (callerWith (fsig [bw p 4 .ro]) peekfSig 4).check imgPeek = false := by decide +kernel
example : (callerWith (fsig [bw p 4 .ro]) peekfSig 4).callInst ((callerTypes.lookup 2).getD E0) peekfSig
    = none := by decide +kernel
/-- With the field, `v` is `q`. -/
example : callerF.callInst ((callerTypes.lookup 2).getD E0) peekfSig = some [(0, p), (1, q)] := by
  decide +kernel

/-- The caller's field is at `p + 4`, not at `p`: nothing gives `v` either. -/
example : (callerWith (fsig [bw p 8 .ro [fld 4 q]]) peekfSig 4).check imgPeek = false := by
  decide +kernel

/-- A read-write range that meets the caller's field: `zero8` may write the word at `p`
    (`missesFields`). -/
example : (callerWith (fsig [bw p 8 .rw [fld 0 q]]) zero8Sig 6).check imgHi = false := by
  decide +kernel
example : (callerWith (fsig [bw p 8 .rw [fld 0 q]]) zero8Sig 6).missesFields
    ((callerTypes.lookup 2).getD E0) p (.lit 8) = false := by decide +kernel

end TypedTests.RV32LendField
