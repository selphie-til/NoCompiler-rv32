import NoCompiler.RV32.Sound.Prog
import TypedTests.RV32LendField

/-
A call lends a callee a range of the caller's stack (unit U22c, docs/rv32/u22-callee-cap-design.md
(L3)): the rules `Fn.stackRange`, `Fn.lendsStack`, `Fn.keptSlot` and `Fn.fieldInst`'s slot case of the
checker, and `Prog.sound`, on hand-written parcels.

The callees (the annotation language, written out):

    fn zeroB [h]                   fn peekS [h, v]
      in     a0: int(h)              in     a0: int(h)
      borrow h ↦ bytes[1] rw         borrow h ↦ bytes[4] ro {0: int(v)}
      stack  0                       where  v ≤ 9
                                     stack  0

`zeroB` is `sb zero, 0(a0)`, `ret`; `peekS` is `c.lw a5, 0(a0)`, `ret`. The callers (`stack 16`) lower
sp by 16, save ra at `sp₀ - 4`, pass sp (`c.mv a0, sp`) and call:

    callerA: addi sp, -16; c.swsp ra, 12(sp); c.mv a0, sp; c.jal zeroB; c.lwsp ra, 12(sp); c.addi sp, 16; ret
    callerB: addi sp, -16; c.swsp ra, 12(sp); c.li a5, 7; c.swsp a5, 0(sp); c.mv a0, sp; c.jal peekS; ...

Accepted: a byte of the frame lent read-write (`callerA`); a word of the frame lent read-only with a
field, whose parameter `v` is the slot's type 7 (`callerB`). The slot at `sp₀ - 4` misses the range
lent read-write, so it stays after the call and `c.lwsp ra` reads it. Refused, each by one reason: a
range below the sp at the call or above the entry sp (`stackRange`); the stack at a tail call
(`lendOk` with `stk` false); the slot of ra lent read-write (`addi a0, sp, 12`): `afterCall` drops it
(`keptSlot`), so `c.lwsp ra` reads an unknown word and `ret` is refused.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32LendStack
open NoCompiler.RV32 TypedTests.RV32Check TypedTests.RV32Lend TypedTests.RV32LendField
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

/-! ## The callees -/

def zeroBSig : Sig := { params := [0], inRegs := [(a0, p)], borrow := [bw p 1 .rw] }

def zeroB : Fn :=
  { sig := zeroBSig, entry := 0x42000040, size := 3, regVar := keptVars, types := [(0, E0), (2, E0)],
    fresh := 30 }

def peekSSig : Sig :=
  { params := [0, 1], inRegs := [(a0, p)], borrow := [bwf p 4 [fld 0 q]], pre := .le q (.lit 9) }

def peekS : Fn := { peek with sig := peekSSig }

def zeroBCode : Array Half := #[0x0023, 0x0005, 0x8082]
def peekCode : Array Half := #[0x411c, 0x8082]

/-! ## The callers -/

/-- `in a0: int(p)`, no borrow, `stack 16`. -/
def ssig : Sig := { params := [0], inRegs := [(a0, p)], stack := 16 }

/-- The types of `callerA` (and of the variant that passes `sp + 12`, with `a0` set to `aOff`). -/
def typesA (aOff : IExpr) : List (Nat × Ty) :=
  let F1 := E0.setReg Reg.sp m16
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := F2.setReg a0 aOff
  let F4 : Ty := { regs := F3.regs.filter (fun q => preservedRegs.contains q.1), facts := [.tt],
                   certs := .search, slots := F2.slots }
  let F5 := F4.setReg Reg.ra raV
  let F6 := { F5.setReg Reg.sp spV with slots := [] }
  [(0, E0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5), (6, F6)]

def callerA : Fn :=
  { sig := ssig, entry := 0x42000000, size := 7, regVar := keptVars, types := typesA m16, fresh := 30,
    callees := [(0x42000040, zeroBSig, [(0x42000040, 6)])] }

def imgA : Code :=
  ⟨[⟨0x42000000, #[0x1141, 0xc606, 0x850a, 0x282d, 0x40b2, 0x0141, 0x8082]⟩, ⟨0x42000040, zeroBCode⟩]⟩

example : imgA.fetch 0x42000004 = some ⟨.rop .add 10 0 2, 2⟩ := by decide
example : imgA.fetch 0x42000006 = some ⟨.jal 1 58, 2⟩ := by decide
example : imgA.fetch 0x42000040 = some ⟨.store .sb 10 0 0, 4⟩ := by decide

/-- `sp₀ - 16 + 7`... the slot's value at `sp₀ - 16` in `callerB`. -/
def seven : IExpr := .lit 7

def typesB : List (Nat × Ty) :=
  let F1 := E0.setReg Reg.sp m16
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := F2.setReg a5 seven
  let F4 := { F3 with slots := [(-16, seven), (-4, raV)] }
  let F5 := F4.setReg a0 m16
  let F6 : Ty := { regs := F5.regs.filter (fun q => preservedRegs.contains q.1), facts := [.tt],
                   certs := .search, slots := F4.slots }
  let F7 := F6.setReg Reg.ra raV
  let F8 := { F7.setReg Reg.sp spV with slots := [] }
  [(0, E0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5), (6, F6), (7, F7), (8, F8)]

def callerB : Fn :=
  { sig := ssig, entry := 0x42000000, size := 9, regVar := keptVars, types := typesB, fresh := 30,
    callees := [(0x42000040, peekSSig, [(0x42000040, 4)])] }

def imgB : Code :=
  ⟨[⟨0x42000000, #[0x1141, 0xc606, 0x479d, 0xc03e, 0x850a, 0x281d, 0x40b2, 0x0141, 0x8082]⟩,
    ⟨0x42000040, peekCode⟩]⟩

example : imgB.fetch 0x42000006 = some ⟨.store .sw 2 15 0, 2⟩ := by decide
example : imgB.fetch 0x4200000a = some ⟨.jal 1 54, 2⟩ := by decide

/-! ## Accepted -/

/-- A byte of the frame lent read-write: `[sp₀ - 16, sp₀ - 15)`, at the sp of the call. -/
theorem prog_a : Prog.ok imgA [callerA, zeroB] = true := by decide +kernel

theorem callerA_meets (T : TokEnv) : Meets imgA callerA.fullDom 0x42000000 T ssig :=
  Prog.sound imgA T [callerA, zeroB] prog_a callerA (by simp)

/-- info: 'TypedTests.RV32LendStack.callerA_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callerA_meets

/-- The slot of ra misses the byte lent read-write: `afterCall` keeps it. -/
example : callerA.afterCall ((typesA m16).lookup 3 |>.getD E0) zeroBSig [(0, m16)] =
    ((typesA m16).lookup 4 |>.getD E0) := by decide +kernel

/-- A word of the frame lent read-only with a field: the callee's `v` is the slot's 7. -/
theorem prog_b : Prog.ok imgB [callerB, peekS] = true := by decide +kernel

theorem callerB_meets (T : TokEnv) :
    MeetsStop imgB callerB.fullDom 0x42000000 T ssig [] :=
  Prog.soundStop imgB T [callerB, peekS] prog_b callerB (by simp)

/-- info: 'TypedTests.RV32LendStack.callerB_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callerB_meets

example : callerB.callInst (typesB.lookup 5 |>.getD E0) peekSSig = some [(0, m16), (1, seven)] := by
  decide +kernel

/-! ## Refused -/

/-- The type at `callerA`'s call. -/
def SA : Ty := (typesA m16).lookup 3 |>.getD E0

/-- Below the sp at the call (`sp₀ - 20`), and across the entry sp (`[sp₀ - 4, sp₀ + 4)`). -/
example : callerA.stackRange SA ⟨-20, [(1, 3)]⟩ (.lit 4) = none := by decide +kernel
example : callerA.stackRange SA ⟨-4, [(1, 3)]⟩ (.lit 8) = none := by decide +kernel
example : callerA.stackRange SA m16 (.lit 4) = some (-16, 4) := by decide +kernel

/-- The stack is lent at a call, not at a tail call. -/
example : callerA.lendOk SA [(0, m16)] zeroBSig true = true := by decide +kernel
example : callerA.lendOk SA [(0, m16)] zeroBSig false = false := by decide +kernel

-- U117: only the live frame can use the stack/global separation at a normal call.
private def sharedWord := bw (.lit 0x40809050) 4 .rw

-- At a normal call, one range is on the live stack and the other must
-- come from an entry borrow. lendOk still checks coverage for both.
private def argWord := bw (.var 1) 4 .rw
example : callerA.lendApart SA [(0, m16)] true (bw p 4 .ro) argWord = true := by decide +kernel
example : callerA.lendApart SA [(0, m16)] true argWord (bw p 4 .ro) = true := by decide +kernel
example : callerA.lendApart SA [(0, m16)] false argWord (bw p 4 .ro) = false := by decide +kernel
example : callerA.lendApart SA [(0, m16), (1, m16)] true argWord (bw p 4 .ro) = false := by
  decide +kernel

example : callerA.lendApart SA [(0, m16)] true (bw p 4 .ro) sharedWord = true := by decide +kernel
example : callerA.lendApart SA [(0, m16)] true sharedWord (bw p 4 .ro) = true := by decide +kernel
example : callerA.lendApart SA [(0, m16)] false (bw p 4 .ro) sharedWord = false := by decide +kernel
example : callerA.lendApart SA [(0, ⟨-20, [(1, 3)]⟩)] true (bw p 4 .ro) sharedWord = false := by
  decide +kernel

/-- The slot of ra lent read-write (`addi a0, sp, 12`, so `[sp₀ - 4, sp₀ - 3)`): the call drops the
    slot, so `c.lwsp ra` gives ra no type and `ret` is refused. -/
def callerC : Fn :=
  { callerA with types := typesA ⟨-4, [(1, 3)]⟩ }

def imgC : Code :=
  ⟨[⟨0x42000000, #[0x1141, 0xc606, 0x0068, 0x282d, 0x40b2, 0x0141, 0x8082]⟩, ⟨0x42000040, zeroBCode⟩]⟩

example : imgC.fetch 0x42000004 = some ⟨.iop .addi 10 2 12, 2⟩ := by decide

example : (callerC.afterCall (typesA ⟨-4, [(1, 3)]⟩ |>.lookup 3 |>.getD E0) zeroBSig
    [(0, ⟨-4, [(1, 3)]⟩)]).slots = [] := by decide +kernel
example : callerC.check imgC = false := by decide +kernel

/-- The stack slot and a borrowed word miss shared words for different reasons. -/
private def separatedCaller : Fn :=
  { callerA with sig := { ssig with
      pre := .and (.dvd 16 (p.add (.lit 4))) (.le (.lit 0x4080905c) p),
      borrow := [sharedWord, bw (.lit 0x4080901c) 4 .rw] } }

private def missesWord (base : IExpr) (addr : Int) :=
  Fn.apart base (.lit 4) (.lit addr) (.lit 4)

example : separatedCaller.smallSeparation SA (missesWord p 0x40809050) = true := by decide +kernel
example : separatedCaller.smallSeparation SA (missesWord p 0x4080905c) = false := by decide +kernel
example : separatedCaller.smallPre SA
    (.and (missesWord m16 0x40809050) (missesWord m16 0x4080901c)) = true := by decide +kernel
example : separatedCaller.callPre SA (missesWord m16 0x40809060) = false := by decide +kernel

-- A nonempty argument range is separate from the live frame. An empty
-- borrow gives no evidence about its base, nor about bytes past its end.
private def withArg (n : Nat) : Fn :=
  { callerA with sig := { ssig with borrow := [bw p n .rw] } }

example : (withArg 4).callPre SA (Fn.apart m16 (.lit 4) p (.lit 4)) = true := by decide +kernel
example : (withArg 0).callPre SA (Fn.apart m16 (.lit 4) p (.lit 4)) = false := by decide +kernel
example : (withArg 4).callPre SA (Fn.apart m16 (.lit 4) p (.lit 8)) = false := by decide +kernel

end TypedTests.RV32LendStack
