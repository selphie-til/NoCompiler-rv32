import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32Check
import TypedTests.RV32Tail

/-
Frozen word fields on borrowed ranges (unit U18a, docs/rv32/u18-loaded-ptr-design.md, (a1)): a
borrow `c ↦ bytes[n]` may carry word fields `{off: int(e)}` over the parameters, which hold at every
point. A 4-byte load at a field's address gets the field's type (`Fn.fieldTy`), so a pointer read out
of memory can be followed; no store touches a field's 4 bytes (`Fn.storeOk`); the fields miss every
constant range (`Fn.fieldsOk`). (Unit U22b) A function with fields may call: a call lends no
read-write range that meets a field (`Fn.missesFields`, TypedTests/RV32LendField.lean).

Hand-written (llvm-mc `-triple=riscv32 -mattr=+m,+c`), at 0x42000000:

    c.lw a5, 0(a0)     -- point 0: a5 := h, the field of c
    c.lw a5, 0(a5)     -- point 1: a5 := w, the field of h
    c.sw a0, 0(a5)     -- point 2: a word of HP_SYSTEM
    ret                -- point 3

with the signature

    fn chase [c, h, w]
      in     a0: int(c)
      borrow c ↦ bytes[4] { 0: int(h) }
      borrow h ↦ bytes[4] { 0: int(w) }
      where  0x60095000 ≤ w ∧ w + 4 ≤ 0x60096000 ∧ 4 ∣ w

Two levels of loaded pointers and a store to the peripheral window. `pre_sat` needs a witness whose
memory holds the two words (`Wit.words`).

The refused cases, each next to the accepted one it differs from: a store into a field's bytes
(TypedTests/RV32Store.lean, `item_field16` against `item_field0`); a witness whose field does not
hold, or whose range with fields lies on the code; a field that may meet a constant
range; a field on a constant range; a half-word load at a symbolic field (no type, so the next load is
refused).

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Field
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

/-- The parameters: `c = 0`, `h = 1`, `w = 20` (the kept registers' variables are 2 to 17). -/
def c : IExpr := .var 0
def h : IExpr := .var 1
def w : IExpr := .var 20

/-- `base ↦ bytes[4] ro { 0: int(ty) }`, its exit fields `out`. -/
def fieldBorrow (base ty : IExpr) (out : Bool := false) : Borrow :=
  let x : BytesCap := { base := base, len := .lit 4, mode := .ro, fields := [{ off := 0, ty := ty }] }
  { cap := { kind := .bytes x }, outFields := if out then x.fields else [] }

/-- HP_SYSTEM, `[0x60095000, 0x60096000)`, a word of it. -/
def winPre : Constr :=
  .and (.le (.lit 0x60095000) w) (.and (.le (w.add (.lit 4)) (.lit 0x60096000)) (.dvd 4 w))

def chaseSig (out : Bool := false) : Sig :=
  { params := [0, 1, 20], inRegs := [(a0, c)],
    borrow := [fieldBorrow c h out, fieldBorrow h w out], pre := winPre }

def chaseCode : Code := Code.single 0x42000000 #[0x411c, 0x439c, 0xc388, 0x8082]

example : chaseCode.fetch 0x42000000 = some ⟨.load .lw a5 a0 0, 2⟩ := by decide
example : chaseCode.fetch 0x42000002 = some ⟨.load .lw a5 a5 0, 2⟩ := by decide
example : chaseCode.fetch 0x42000004 = some ⟨.store .sw a5 a0 0, 2⟩ := by decide
example : chaseCode.fetch 0x42000006 = some ⟨.jalr 0 1 0, 2⟩ := by decide

def T0 : Ty := ⟨[(a0, c)] ++ keptTy, [], .search, [], false, none⟩
def T1 : Ty := T0.setReg a5 h
def T2 : Ty := T1.setReg a5 w

def chaseFn (sig : Sig) : Fn :=
  { sig := sig, entry := 0x42000000, size := 4, regVar := keptVars, fresh := 30,
    types := [(0, T0), (1, T1), (2, T2), (3, T2)] }

def chase : Fn := chaseFn (chaseSig)

theorem chase_check : chase.check chaseCode = true := by decide +kernel

/-- `chase` meets its signature: from every entry state whose two fields hold, it reads `h` out of
    `c`'s word, `w` out of `h`'s, and writes a word of HP_SYSTEM at `w`. -/
theorem chase_meets (T : TokEnv) :
    Meets chaseCode [(0x42000000, 8)] 0x42000000 T (chaseSig) :=
  chase.check_sound chaseCode T chase_check rfl

/-- info: 'TypedTests.RV32Field.chase_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chase_meets

/-- The exit fields may be the entry ones: they still hold at the return. -/
def chaseOut : Fn := chaseFn (chaseSig true)
theorem chaseOut_check : chaseOut.check chaseCode = true := by decide +kernel
theorem chaseOut_meets (T : TokEnv) :
    Meets chaseCode [(0x42000000, 8)] 0x42000000 T (chaseSig true) :=
  chaseOut.check_sound chaseCode T chaseOut_check rfl

/-- Exit fields that differ from the entry ones are refused (`borrowOk`). -/
def otherOut : Sig :=
  { chaseSig with
    borrow := [{ fieldBorrow c h with outFields := [{ off := 0, ty := w }] }, fieldBorrow h w] }
example : (chaseFn otherOut).check chaseCode = false := by decide +kernel
example : (chaseFn otherOut).structOk = false := by decide +kernel

/-! ## `pre_sat`: a witness whose memory holds the fields -/

/-- `c` and `h` in SRAM, `w` in HP_SYSTEM; the word at `c` is `h`, the word at `h` is `w`. -/
def chaseWit : Wit :=
  { vals := [(0, 0x40810000), (1, 0x40810010), (20, 0x60095000)], sp := 0x40820000,
    ra := 0x4200c000, words := [(0x40810000, 0x40810010), (0x40810010, 0x60095000)] }
example : chase.satOk chaseCode chaseWit = true := by decide +kernel

theorem chase_pre_sat (T : TokEnv) :
    ∃ (a : NoCompiler.Typed.Val × TokFp) (s : State),
      Entry [(0x42000000, 8)] 0x42000000 s ∧ (Sig.spec (chaseSig) T).pre a s ∧
        Protected chaseCode ((Sig.spec (chaseSig) T).perm a s) :=
  chase.pre_sat chaseCode T chase_check chaseWit (by decide +kernel)

/-- info: 'TypedTests.RV32Field.chase_pre_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chase_pre_sat

/-- Refused: the memory does not hold the second field (the word at `h` is 0). -/
example : chase.satOk chaseCode { chaseWit with words := [(0x40810000, 0x40810010)] } = false := by
  decide +kernel
/-- Refused: `h`'s range is the first word of the code, a range with fields on the image (the word
    written there is the code's own, so the field holds; `Protected` reads the range). -/
def hWit (hv : Int) (hw : Word) : Wit :=
  { chaseWit with vals := [(0, 0x40810000), (1, hv), (20, 0x60095000)]
                  words := [(0x40810000, hw), (hw, 0x60095000)] }
example : chase.satOk chaseCode (hWit 0x42000000 0x42000000) = false := by decide +kernel
/-- Accepted: the same range just below the code. -/
example : chase.satOk chaseCode (hWit 0x41fffffc 0x41fffffc) = true := by decide +kernel

/-! ## A half-word load at a symbolic field gives no type -/

/-- `lhu a5, 0(a0)` at point 0 (4 bytes), then the same. -/
def halfCode : Code := Code.single 0x42000000 #[0x5783, 0x0005, 0x439c, 0xc388, 0x8082]

example : halfCode.fetch 0x42000000 = some ⟨.load .lhu a5 a0 0, 4⟩ := by decide

def halfFn (T2' : Ty) : Fn :=
  { sig := chaseSig, entry := 0x42000000, size := 5, regVar := keptVars, fresh := 30,
    types := [(0, T0), (2, T2'), (3, T2), (4, T2)] }

/-- Refused: claiming `a5 = h` after the `lhu`. -/
example : (halfFn T1).check halfCode = false := by decide +kernel
example : (halfFn T1).instr halfCode 0 = false := by decide +kernel
/-- Refused too with `a5` unknown: the next load is through a pointer nothing is known of. -/
def T1any : Ty := ⟨[(a0, c)] ++ keptTy, [], .search, [], false, none⟩
example : (halfFn T1any).check halfCode = false := by decide +kernel
example : (halfFn T1any).instr halfCode 2 = false := by decide +kernel

/-! ## A field and a constant range -/

/-- `base ↦ bytes[len] ro` with the fields, borrowed. -/
def roBorrow (base len : IExpr) (fields : List Field) : Borrow :=
  let x : BytesCap := { base := base, len := len, mode := .ro, fields := fields }
  { cap := { kind := .bytes x }, outFields := [] }

/-! ## U107: unsigned loads inside a constant word field -/

def narrowCode (funct off : Nat) : Code :=
  Code.single 0x42000000 #[BitVec.ofNat 16 (0x0503 + funct * 4096),
    BitVec.ofNat 16 (5 + off * 16), 0x8082]

def narrowFn (v : Int) : Fn :=
  let sig : Sig :=
    { params := [0], inRegs := [(a0, c)], outRegs := [(a0, .lit v)],
      borrow := [roBorrow c (.lit 8) [{ off := 0, ty := .lit (-19088744) }]] }
  { sig := sig, entry := 0x42000000, size := 3, regVar := keptVars, fresh := 30,
    types := [(0, T0), (2, T0.setReg a0 (.lit v))] }

def dropped : Ty := { T0 with fieldsDropped := true }

example : (narrowFn 0).fieldLoadTy dropped .lw c = none := by decide +kernel
example : (narrowFn 0).fieldLoadTy dropped .lhu c = none := by decide +kernel
example : (narrowFn 0).fieldLoadTy dropped .lbu c = none := by decide +kernel
example : Fn.subId dropped T0 = false := by decide +kernel
example : Fn.subId T0 dropped = true := by decide +kernel

def replaced (n : Int) : Ty := { dropped with savedWord := some (c, .lit n) }

example : Fn.subId dropped (replaced 7) = false := by decide +kernel
example : Fn.subId (replaced 7) (replaced 8) = false := by decide +kernel
example : Fn.subId (replaced 7) dropped = true := by decide +kernel
example : (narrowFn 0).fieldLoadTy (replaced 7) .lw c = some (.lit 7) := by decide +kernel
example : (narrowFn 0).fieldLoadTy (replaced 7) .lw (c.add (.lit 4)) = none := by decide +kernel

example : (narrowFn 0x98).check (narrowCode 4 0) = true := by decide +kernel
example : (narrowFn 0xba).check (narrowCode 4 1) = true := by decide +kernel
example : (narrowFn 0xdc).check (narrowCode 4 2) = true := by decide +kernel
example : (narrowFn 0xfe).check (narrowCode 4 3) = true := by decide +kernel
example : (narrowFn 0xba98).check (narrowCode 5 0) = true := by decide +kernel
example : (narrowFn 0xfedc).check (narrowCode 5 2) = true := by decide +kernel
example : (narrowFn 0xfedcba98).check (narrowCode 2 0) = true := by decide +kernel

example : (narrowFn 0xdcfe).check (narrowCode 5 2) = false := by decide +kernel
example : (narrowFn 0x98).check (narrowCode 4 4) = false := by decide +kernel
example : (narrowFn 0xfedc).check (narrowCode 5 1) = false := by decide +kernel
example : (narrowFn 0xfedc).check (narrowCode 5 3) = false := by decide +kernel
example : (narrowFn 0xfe).check (narrowCode 0 3) = false := by decide +kernel
example : (narrowFn 0xfedc).check (narrowCode 1 2) = false := by decide +kernel

theorem narrow_meets (T : TokEnv) :
    Meets (narrowCode 5 2) [(0x42000000, 6)] 0x42000000 T (narrowFn 0xfedc).sig :=
  (narrowFn 0xfedc).check_sound (narrowCode 5 2) T (by decide +kernel) rfl

example : (narrowFn 0xfedc).satOk (narrowCode 5 2)
    { vals := [(0, 0x40810000)], sp := 0x40820000, ra := 0x4200c000,
      words := [(0x40810000, 0xfedcba98)] } = true := by decide +kernel

/-- info: 'TypedTests.RV32Field.narrow_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms narrow_meets

/-- A read-only borrow of the constant range `[0x40810000, 0x40810010)` next to the fields; the
    entry constraint keeps `c`'s word below it, and `h`'s too when `sep`. -/
def constSig (sep : Bool) : Sig :=
  { chaseSig with
    borrow := chaseSig.borrow ++ [roBorrow (.lit 0x40810000) (.lit 16) []],
    pre := if sep then
      .and winPre (.and (.le (c.add (.lit 4)) (.lit 0x40810000)) (.le (h.add (.lit 4)) (.lit 0x40810000)))
    else .and winPre (.le (c.add (.lit 4)) (.lit 0x40810000)) }
example : (chaseFn (constSig true)).check chaseCode = true := by decide +kernel
/-- Refused when `h`'s word may lie in the constant range (`fieldsOk`). -/
example : (chaseFn (constSig false)).check chaseCode = false := by decide +kernel
example : (chaseFn (constSig false)).fieldsOk = false := by decide +kernel

/-- A field on a constant range is refused (`borrowOk`): the range is a shared region, whose bytes
    may change. Without the field the borrow is accepted. -/
def onConst (fields : List Field) : Sig :=
  { params := [], inRegs := [], borrow := [roBorrow (.lit 0x40810000) (.lit 4) fields] }
def onConstFn (fields : List Field) : Fn :=
  { sig := onConst fields, entry := 0x42000000, size := 1, regVar := keptVars, fresh := 30,
    types := [(0, ⟨keptTy, [], .search, [], false, none⟩)] }
def retCode : Code := Code.single 0x42000000 #[0x8082]
example : (onConstFn []).check retCode = true := by decide +kernel
example : (onConstFn [{ off := 0, ty := .lit 7 }]).check retCode = false := by decide +kernel
example : (onConstFn [{ off := 0, ty := .lit 7 }]).structOk = false := by decide +kernel

/-! ## A field and a call -/

open TypedTests.RV32Tail in
/-- `flash_init_state` (TypedTests/RV32Tail.lean: a live call at point 2, a tail call at point 5)
    with a read-only borrow of a parameter, with or without a field. (Unit U22b) The callees borrow
    nothing, so the field is accepted at the call and at the tail call; before U22b it was refused
    there (a function with fields made no call). -/
def fsWith (fields : List Field) : Fn :=
  { fs with sig := { sigFs with params := [0], borrow := [roBorrow c (.lit 4) fields] } }

example : (fsWith []).check TypedTests.RV32Tail.code = true := by decide +kernel
example : (fsWith [{ off := 0, ty := .lit 7 }]).check TypedTests.RV32Tail.code = true := by
  decide +kernel

/-- A mutable recursion counter has an entry value but no promised exit value. -/
def depthSig (n : Int) (keep : Bool := false) : Sig :=
  let x : BytesCap := { base := c, len := .lit 4, mode := .rw, fields := [{off := 0, ty := .lit n}] }
  { params := [0], inRegs := [(a0, c)], pre := .dvd 4 c,
    borrow := [{ cap := {kind := .bytes x}, outFields := if keep then x.fields else [] }] }

example : Fn.fieldFree (depthSig 2) = false := by decide +kernel
example : Fn.fieldFree { (depthSig 2) with borrow :=
    [{ cap := {kind := .bytes { base := c, len := .lit 4, mode := .rw }}, outFields := [] }] } = true :=
  by decide +kernel

def depthFn := chaseFn (depthSig 2)
def depthTy : Ty := { T0 with facts := [.dvd 4 c] }

example : depthFn.lendOk depthTy [] (depthSig 2) true = true := by decide +kernel
example : depthFn.lendOk depthTy [] (depthSig 2) false = true := by decide +kernel
example : depthFn.lendOk depthTy [] (depthSig 3) false = false := by decide +kernel
example : depthFn.lendOk depthTy [] (depthSig 2 true) false = false := by decide +kernel
example : (chaseFn (depthSig 2 true)).lendOk depthTy [] (depthSig 2) false = false := by decide +kernel
example : (depthFn.afterCall depthTy (depthSig 2) [] (depthFn.callDrops depthTy [] (depthSig 2))).fieldsDropped = true :=
  by decide +kernel


end TypedTests.RV32Field
