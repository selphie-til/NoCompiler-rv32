import NoCompiler.RV32.Check

namespace TypedTests.RV32U27
open NoCompiler.RV32

-- Test the kernel's image and control-flow gates independently of Rust's ROM reader.
private def body : Seg :=
  ⟨0x400250d6, #[0xf2ef, 0x64d0, 0xa0ef, 0xc40f, 0x3513, 0x0015, 0xf06f, 0x6650]⟩
private def save : Seg := ⟨0x40034f22, #[0x1141, 0xc04a, 0xc226, 0xc422, 0xc606, 0x8282]⟩
private def restore : Seg := ⟨0x40034f46, #[0x4902, 0x4492, 0x4422, 0x40b2, 0x0141, 0x8082]⟩
private def points (s : Seg) :=
  (List.range 6).map fun i => (s.base - body.base).toNat / 2 + i

private def emptyTy : Ty := { regs := [], facts := [] }
private def f : Fn :=
  { entry := body.base, size := 32574, regVar := [], loops := [], fresh := 0
    types := ([0, 2, 4, 6] ++ points save ++ points restore).map (·, emptyTy)
    sig := { params := [], inRegs := [], borrow := [], take := [], pre := .tt,
             outVars := [], outRegs := [], give := [], post := .tt, stack := 16 } }

example : f.pointsOk ⟨[body, save, restore]⟩ = true := by decide +kernel
example : f.pointsOk ⟨[body, save]⟩ = false := by decide +kernel
example : f.pointsOk ⟨[body, { save with halves := save.halves.set! 5 0x8082 }, restore]⟩ =
    false := by decide +kernel
example : f.pointsOk ⟨[body, save, { restore with halves := restore.halves.set! 3 0x0001 }]⟩ =
    false := by decide +kernel

private def resume (link : Nat) : Option Nat := do
  let d ← save.fetch 0x40034f2c
  let (k, _) ← f.romFrameSucc ((0x40034f2c - 0x400250d6) / 2) (emptyTy.setReg 5 (.lit link)) d
  return k

example : resume 0x400250da = some 2 := by decide +kernel
example : resume 0x400250de = none := by decide +kernel

-- The actual return PCs in uart_tx_one_char and uart_tx_one_char3.
example : ¬ f.dom.mem 0x40025474 := by decide +kernel
example : ¬ f.dom.mem 0x400254f6 := by decide +kernel
example : f.dom.mem 0x40034f2c := by decide +kernel
example : f.dom.mem 0x40034f50 := by decide +kernel

-- U31: one physical copy of each helper, different links and instruction widths.
private def uart (pc : Word) (starts : List Nat) : Fn :=
  let aux := fun (s : Seg) => (List.range 6).map fun i => (s.base - pc).toNat / 2 + i
  { f with entry := pc, size := (0x40034f52 - pc.toNat) / 2
           types := (starts ++ aux save ++ aux restore).map (·, emptyTy) }

private def tx := uart 0x40025340 [0,2,3,4,6,7,8,10,11,13,14,16,17,18]
private def flush := uart 0x40025368 [0,2,3,4,6,7]
private def uartImage : Code :=
  ⟨[⟨tx.entry, tx.romBody⟩, ⟨flush.entry, flush.romBody⟩, save, restore]⟩

example : tx.pointsOk uartImage && flush.pointsOk uartImage := by decide +kernel
example : (uart 0x40025368 [0,1,2,3,4,6,7]).pointsOk uartImage = false := by decide +kernel
example : flush.pointsOk ⟨[⟨flush.entry, flush.romBody.set! 2 0x0001⟩, save, restore]⟩ =
    false := by decide +kernel
example : tx.pointsOk ⟨[⟨flush.entry, flush.romBody⟩, save, restore]⟩ = false := by decide +kernel

-- U33: the nonblocking receiver has an early return via a backwards jump.
-- Check the exact instruction boundaries, including the code after the restore jump.
private def rx := uart 0x400253ac [0,2,3,4,6,7,8,10,12,13,15,16]
private def waitRx := uart 0x40025394 [0,2,3,4,6,7,8,10]
private def rxImage : Code :=
  ⟨[⟨rx.entry, rx.romBody⟩, ⟨waitRx.entry, waitRx.romBody⟩, save, restore]⟩

example : rx.pointsOk rxImage && waitRx.pointsOk rxImage := by decide +kernel
example : (uart 0x400253ac [0,2,3,4,6,7,8,10,12,13]).pointsOk rxImage = false := by decide +kernel
example : rx.pointsOk ⟨[⟨rx.entry, rx.romBody.set! 10 0x0001⟩, save, restore]⟩ =
    false := by decide +kernel
example : ¬ rx.dom.mem 0x4002559a := by decide +kernel
example : ¬ waitRx.dom.mem 0x40025576 := by decide +kernel

private def switchTx := uart 0x4002542c [0,2,4]
example : switchTx.pointsOk ⟨[⟨switchTx.entry, switchTx.romBody⟩, save, restore]⟩ :=
  by decide +kernel
example : switchTx.pointsOk ⟨[⟨switchTx.entry, switchTx.romBody.set! 2 0x0001⟩, save, restore]⟩ =
    false := by decide +kernel
example : ¬ switchTx.dom.mem 0x4001cf32 := by decide +kernel

-- U35: at +0x18 the serial call resumes at +0x1c in the outer body.
private def outerFlush := uart 0x40025512 [0,2,3,5,7,9,10,12,14]
private def serialDom := flush.dom ++ [(0x4003883e, 18)]
example : outerFlush.pointsOk ⟨[⟨outerFlush.entry, outerFlush.romBody⟩, save, restore]⟩ :=
  by decide +kernel
example : outerFlush.callDomOk 12 flush.entry serialDom := by decide +kernel
example : outerFlush.callDomOk 12 tx.entry serialDom = false := by decide +kernel
example : outerFlush.callDomOk 12 flush.entry ((0x4002552e, 2) :: serialDom) = false :=
  by decide +kernel
example : outerFlush.callDomOk 12 flush.entry ((save.base, 10) :: serialDom) = false :=
  by decide +kernel
example : outerFlush.callDomOk 12 flush.entry ((restore.base + 2, 12) :: serialDom) = false :=
  by decide +kernel
-- Even with just the shared fragments overlapping, a link into save_0 must fail.
example : outerFlush.callDomOk ((0x40034f22 - 0x40025512) / 2 - 2) flush.entry serialDom =
    false := by decide +kernel
-- Only the two-byte link is in restore_0. The four-byte link is just past it.
example : outerFlush.callDomOk ((0x40034f50 - 0x40025512) / 2 - 1) flush.entry serialDom =
    false := by decide +kernel

end TypedTests.RV32U27
