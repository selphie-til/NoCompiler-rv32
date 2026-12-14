import NoCompiler.RV32.Sound.Main
import NoCompiler.RV32.Frame
import TypedTests.RV32Check

/-
The RV32 checker (NoCompiler/RV32/Check.lean) on the two store-only leaves cut from the ESP32-C61
fixture (tests/rv32/fixtures/esp32c61.elf), with hand-written records (phase5-widening-design.md,
unit U7: stores to a borrowed read-write byte range, no fields):

* `vListInitialiseItem` (0x4200b28c, 6 bytes): `sw zero, 16(a0)`, `ret`. FreeRTOS clears the
  `pvContainer` of a `ListItem_t`.
* `vListInitialise` (0x4200b278, 20 bytes): `addi a5, a0, 8`, then `sw` at offsets 4, 8, 12, 16 and 0.
  FreeRTOS initialises a `List_t`.

The signature of both (`nocompiler`'s annotation language, written out):

    fn vListInitialise [p]
      in     a0: int(p)
      borrow p ↦ bytes[20] rw
      where  4 ∣ p
      stack  0

`bytes[20]` is the smallest range that covers every store of `vListInitialise` (the size of `List_t`
is read off the offsets; FreeRTOS's configuration is not checked). A store keeps the type of the
point: the stored value is not recorded, since a borrowed range has no fields to say anything of it.

The tests that matter: a store through a read-only borrow, outside the range, misaligned, or through
a register nothing is known of, and (unit U18a) a store into the 4 bytes of a field, are refused; the witness of `pre_sat`
(`Fn.satOk`) is refused when a read-write range covers the code or another capability.

The parcels are the output of `nocompiler safe disasm FILE --function NAME --lean`.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Store
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

def a4 : Reg := 14

/-- The parameter `p = 0`; the kept registers' variables are 2 to 17 (`keptVars`). -/
def p : IExpr := .var 0

/-- `base ↦ bytes[len]` with the mode, borrowed. -/
def borrowOf (base len : IExpr) (mode : Mode) : Borrow :=
  { cap := { kind := .bytes { base := base, len := len, mode := mode } }, outFields := [] }

/-- `fn vListInitialise [p]  in a0: int(p)  borrow p ↦ bytes[20] rw  where 4 ∣ p  stack 0`. -/
def listSig : Sig :=
  { params := [0], inRegs := [(a0, p)], borrow := [borrowOf p (.lit 20) .rw], pre := .dvd 4 p }

/-- The type at the entry. -/
def T0 : Ty := ⟨[(a0, p)] ++ keptTy, [], .search, [], false, none⟩

/-! ## vListInitialiseItem -/

def itemCode : Code := Code.single 0x4200b28c #[0x2823, 0x0005, 0x8082]

example : itemCode.fetch 0x4200b28c = some ⟨.store .sw a0 0 16, 4⟩ := by decide
example : itemCode.fetch 0x4200b290 = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- The store keeps the type: parcel 2, the return, has the entry's. -/
def item : Fn :=
  { sig := listSig, entry := 0x4200b28c, size := 3, regVar := keptVars,
    types := [(0, T0), (2, T0)], fresh := 30 }

theorem item_check : item.check itemCode = true := by decide +kernel

/-- `vListInitialiseItem` meets its signature: from every entry state with `p` 4-aligned and the 20
    bytes at `p` borrowed read-write, it stays inside its 6 bytes, writes only inside those 20 bytes
    (the store at 16 to 19), never gets stuck, terminates, and returns to `ra` with the callee-saved
    registers as on entry. -/
theorem item_meets (T : TokEnv) : Meets itemCode [(0x4200b28c, 6)] 0x4200b28c T listSig :=
  item.check_sound itemCode T item_check rfl

/-- info: 'TypedTests.RV32Store.item_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms item_meets

/-- The memory frame (`VerifiedImg.frame`, RV32/Frame.lean), applied to `vListInitialiseItem`: it
    returns as `Done` says and every byte outside the 20 it may write (the stack region is empty) is
    as it was. -/
theorem item_frame (T : TokEnv) (a : NoCompiler.Typed.Val × TokFp) (s : State)
    (he : Entry [(0x4200b28c, 6)] 0x4200b28c s) (hpre : (Sig.spec listSig T).pre a s) :
    Exec itemCode ((Sig.spec listSig T).perm a s) [(0x4200b28c, 6)]
      (fun s' => (Sig.spec listSig T).Done a s s' ∧
        ∀ x, ¬ ((Sig.spec listSig T).perm a s).writable x → s'.mem x = s.mem x) s :=
  VerifiedImg.frame (item_meets T) a s he hpre

/-- info: 'TypedTests.RV32Store.item_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms item_frame

/-! ## vListInitialise -/

def listCode : Code :=
  Code.single 0x4200b278 #[
    0x0793, 0x0085, 0xc15c, 0x577d, 0xc518, 0xc55c, 0xc91c, 0x2023, 0x0005, 0x8082]

example : listCode.fetch 0x4200b278 = some ⟨.iop .addi a5 a0 8, 4⟩ := by decide
example : listCode.fetch 0x4200b27c = some ⟨.store .sw a0 a5 4, 2⟩ := by decide
example : listCode.fetch 0x4200b27e = some ⟨.iop .addi a4 0 (-1), 2⟩ := by decide
example : listCode.fetch 0x4200b280 = some ⟨.store .sw a0 a4 8, 2⟩ := by decide
example : listCode.fetch 0x4200b282 = some ⟨.store .sw a0 a5 12, 2⟩ := by decide
example : listCode.fetch 0x4200b284 = some ⟨.store .sw a0 a5 16, 2⟩ := by decide
example : listCode.fetch 0x4200b286 = some ⟨.store .sw a0 0 0, 4⟩ := by decide
example : listCode.fetch 0x4200b28a = some ⟨.jalr 0 1 0, 2⟩ := by decide

/-- After `addi a5, a0, 8`, a5 is `p + 8`; after `li a4, -1`, a4 is `-1`. The stores keep the type. -/
def listTypes : List (Nat × Ty) :=
  let S2 := T0.setReg a5 (p.add (.lit 8))
  let S4 := S2.setReg a4 (.lit (-1))
  [(0, T0), (2, S2), (3, S2), (4, S4), (5, S4), (6, S4), (7, S4), (9, S4)]

def list : Fn :=
  { sig := listSig, entry := 0x4200b278, size := 10, regVar := keptVars, types := listTypes,
    fresh := 30 }

theorem list_check : list.check listCode = true := by decide +kernel

theorem list_meets (T : TokEnv) : Meets listCode [(0x4200b278, 20)] 0x4200b278 T listSig :=
  list.check_sound listCode T list_check rfl

/-- info: 'TypedTests.RV32Store.list_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_meets

/-! ## `pre_sat`: the precondition can hold, and the writable bytes are clear of the code -/

/-- `p = 0`, an sp, and an ra outside both functions' code. -/
def listWit : Wit := { vals := [(0, 0)], sp := 0x40820000, ra := 0x4200c000 }
example : list.satOk listCode listWit = true := by decide +kernel

/-- The existence of an entry state, with the permission `Protected` on the image. -/
theorem list_pre_sat (T : TokEnv) :
    ∃ (a : NoCompiler.Typed.Val × TokFp) (s : State),
      Entry [(0x4200b278, 20)] 0x4200b278 s ∧ (Sig.spec listSig T).pre a s ∧
        Protected listCode ((Sig.spec listSig T).perm a s) :=
  list.pre_sat listCode T list_check listWit (by decide +kernel)

/-- info: 'TypedTests.RV32Store.list_pre_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_pre_sat

/-- A witness whose `p` is the code's own address: the 20 bytes it may write are the 20 bytes of the
    function. The precondition holds (`4 ∣ p`) and `satOk` refuses it, for `Protected`. -/
def onCodeWit : Wit := { listWit with vals := [(0, 0x4200b278)] }
example : list.satOk listCode onCodeWit = false := by decide +kernel
/-- ... and a range that overlaps only the end of the code. -/
def overlapWit : Wit := { listWit with vals := [(0, 0x4200b284)] }
example : list.satOk listCode overlapWit = false := by decide +kernel
/-- ... just below the code is fine. -/
def belowWit : Wit := { listWit with vals := [(0, 0x4200b278 - 20)] }
example : list.satOk listCode belowWit = true := by decide +kernel

/-- Two read-write borrows `p ↦ bytes[20]` and `q ↦ bytes[8]` (`q` in a1) on the same code: the
    record is as before (a1 is typed), and the witness must keep the two ranges apart. -/
def twoSig : Sig :=
  { params := [0, 1], inRegs := [(a0, p), (a1, .var 1)],
    borrow := [borrowOf p (.lit 20) .rw, borrowOf (.var 1) (.lit 8) .rw], pre := .dvd 4 p }
def twoTy : Ty := ⟨[(a0, p), (a1, .var 1)] ++ keptTy, [], .search, [], false, none⟩
def two : Fn :=
  { sig := twoSig, entry := 0x4200b28c, size := 3, regVar := keptVars,
    types := [(0, twoTy), (2, twoTy)], fresh := 30 }
example : two.check itemCode = true := by decide +kernel
example : two.satOk itemCode { listWit with vals := [(0, 0), (1, 64)] } = true := by decide +kernel
example : two.satOk itemCode { listWit with vals := [(0, 0), (1, 0)] } = false := by decide +kernel
example : two.satOk itemCode { listWit with vals := [(0, 0), (1, 16)] } = false := by decide +kernel
example : two.satOk itemCode { listWit with vals := [(0, 0), (1, 20)] } = true := by decide +kernel

/-! ## Negative variants -/

/-- The borrow is read-only: the store has no writable range. -/
def roFn : Fn := { item with sig := { listSig with borrow := [borrowOf p (.lit 20) .ro] } }
theorem item_ro : roFn.check itemCode = false := by decide +kernel
example : roFn.structOk = true := by decide +kernel
example : roFn.instr itemCode 0 = false := by decide +kernel

/-- The range is 4 bytes short, `bytes[16]`: the store at 16 ends at 20. -/
def shortFn : Fn := { item with sig := { listSig with borrow := [borrowOf p (.lit 16) .rw] } }
theorem item_short : shortFn.check itemCode = false := by decide +kernel
example : shortFn.instr itemCode 0 = false := by decide +kernel

/-- The list is the same: the store at offset 16 of `vListInitialise` is out of a 16-byte range, and the
    four before it are not. -/
def listShortFn : Fn := { list with sig := { listSig with borrow := [borrowOf p (.lit 16) .rw] } }
theorem list_short : listShortFn.check listCode = false := by decide +kernel
example : (List.range 5).all (listShortFn.instr listCode) = true := by decide +kernel
example : listShortFn.instr listCode 6 = false := by decide +kernel

/-- `p` is not known to be 4-aligned: the first word store may be misaligned. -/
def unalignedFn : Fn := { item with sig := { listSig with pre := .tt } }
theorem item_unaligned : unalignedFn.check itemCode = false := by decide +kernel
example : unalignedFn.instr itemCode 0 = false := by decide +kernel

/-- ... or only 2-aligned. -/
def halfFn : Fn := { item with sig := { listSig with pre := .dvd 2 p } }
theorem item_half : halfFn.check itemCode = false := by decide +kernel

/-- A store through a register nothing is known of: `c.sw a5, 4(a4)` at the second instruction, where
    a4 has no type yet. -/
def wildCode : Code := listCode.setHalf 2 0xc35c
example : wildCode.fetch 0x4200b27c = some ⟨.store .sw a4 a5 4, 2⟩ := by decide
theorem list_wild : list.check wildCode = false := by decide +kernel
example : list.instr wildCode 2 = false := by decide +kernel

/-- A store through a register whose type is known but that is not the borrowed pointer itself:
    `c.sw a5, 4(a5)` stores at `p + 12`, inside the range, so it is accepted; `c.sw a5, 12(a5)` stores at
    `p + 20`, past it, and is not. -/
def insideCode : Code := listCode.setHalf 2 0xc3dc
example : insideCode.fetch 0x4200b27c = some ⟨.store .sw a5 a5 4, 2⟩ := by decide
theorem list_inside : list.check insideCode = true := by decide +kernel
def pastCode : Code := listCode.setHalf 2 0xc7dc
example : pastCode.fetch 0x4200b27c = some ⟨.store .sw a5 a5 12, 2⟩ := by decide
theorem list_past : list.check pastCode = false := by decide +kernel
example : list.instr pastCode 2 = false := by decide +kernel

/-- (unit U18a) A borrow with a word field `{off: int(0)}`: a field holds at every point, so a store
    may not touch its 4 bytes. The store at `p + 16` misses a field at offset 0 and is accepted; it
    meets a field at offset 16 and is refused, at the store. -/
def fieldCap (off : Nat) : BytesCap :=
  { base := p, len := .lit 20, mode := .rw, fields := [{ off := off, ty := .lit 0 }] }
def fieldBorrow (off : Nat) : Borrow := { cap := { kind := .bytes (fieldCap off) }, outFields := [] }
def fieldFn (off : Nat) : Fn := { item with sig := { listSig with borrow := [fieldBorrow off] } }
theorem item_field0 : (fieldFn 0).check itemCode = true := by decide +kernel
theorem item_field16 : (fieldFn 16).check itemCode = false := by decide +kernel
example : (fieldFn 16).structOk = true := by decide +kernel
example : (fieldFn 16).instr itemCode 0 = false := by decide +kernel

/-- A read-write borrow on the heap is outside the profile too. -/
def heapCap : BytesCap := { base := p, len := .lit 20, mode := .rw, heap := true }
def heapBorrow : Borrow := { cap := { kind := .bytes heapCap }, outFields := [] }
def heapFn : Fn := { item with sig := { listSig with borrow := [heapBorrow] } }
theorem item_heap : heapFn.check itemCode = false := by decide +kernel
example : heapFn.structOk = false := by decide +kernel

end TypedTests.RV32Store
