import NoCompiler.RV32.Check

namespace TypedTests.RV32U53
open NoCompiler.RV32

-- Physical ROM span starting at __riscv_restore_12. Verify that each
-- alternative entry fetches the same instructions as its own suffix.
private def shared : Seg :=
  ⟨0x40034f2e, #[0x4db2,0x0141,0x4d02,0x4c92,0x4c22,0x4bb2,0x0141,0x4b02,
                0x4a92,0x4a22,0x49b2,0x0141,0x4902,0x4492,0x4422,0x40b2,0x0141,0x8082]⟩

private def suffixOk (s : Seg) : Bool :=
  s.base + BitVec.ofNat 32 (2*s.halves.size) == 0x40034f52 &&
  (List.range s.halves.size).all fun i =>
    let pc := s.base + BitVec.ofNat 32 (2*i)
    match s.fetch pc with
    | some d => d.len == 2 && shared.fetch pc == some d
    | none => false

private def small : Seg := ⟨0x40034f46, #[0x4902,0x4492,0x4422,0x40b2,0x0141,0x8082]⟩
example : suffixOk small = true := by decide +kernel
example : suffixOk ⟨0x40034f3c, #[0x4b02,0x4a92,0x4a22,0x49b2,0x0141] ++ small.halves⟩ = true :=
  by decide +kernel
example : suffixOk ⟨0x40034f32, shared.halves.extract 2 18⟩ = true := by decide +kernel
example : suffixOk { small with halves := small.halves.set! 5 1 } = false := by decide +kernel
example : suffixOk { small with base := 0x40034f44 } = false := by decide +kernel

private def frameFn (entry : Word) (points : List Nat) : Fn :=
  { entry, sig := { params := [], inRegs := [] },
    size := (0x40034f52 - entry.toNat) / 2, regVar := [], fresh := 0,
    types := points.map fun k => (k, ⟨[], [], .search, [], false, none⟩) }

private def smallFn : Fn :=
  let entry : Word := 0x400250d6
  frameFn entry ([0, 2, 4, 6] ++
    (List.range 6).map (fun i => (0x40034f22 - entry.toNat) / 2 + i) ++
    (List.range 6).map (fun i => (0x40034f46 - entry.toNat) / 2 + i))

private def largeFn : Fn :=
  let entry : Word := 0x4001f7fc
  frameFn entry ([0, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22,
    23, 24, 25, 27, 29, 30, 31, 32, 33, 35, 36, 37] ++
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12].map fun i => (0x40034f08 - entry.toNat) / 2 + i) ++
    (List.range 11).map (fun i => (0x40034f3c - entry.toNat) / 2 + i))

private def restore4 : Seg := ⟨0x40034f3c, shared.halves.extract 7 18⟩

private def codeWithRestore (s : Seg) : Code :=
  ⟨[⟨smallFn.entry, smallFn.romBody⟩, ⟨largeFn.entry, largeFn.romBody⟩,
    ⟨0x40034f08, Fn.romHelper 0x40034f08⟩, ⟨0x40034f22, Fn.romHelper 0x40034f22⟩, s]⟩

example : largeFn.pointsOk (codeWithRestore restore4) = true := by decide +kernel
example : ({ largeFn with types := largeFn.types ++ [(1, (⟨[], [], .search, [], false, none⟩ : Ty))] }).pointsOk
    (codeWithRestore restore4) = false := by decide +kernel
example : smallFn.pointsOk (codeWithRestore restore4) = true := by decide +kernel
example : smallFn.pointsOk (codeWithRestore { restore4 with
    halves := restore4.halves.set! 5 0x0001 }) = false := by decide +kernel
example : smallFn.callDomOk 2 largeFn.entry largeFn.dom = true := by decide +kernel
example : largeFn.callDomOk 2 smallFn.entry smallFn.dom = true := by decide +kernel
example : smallFn.callDomOk 2 largeFn.entry
    ((0x40034f3c, 20) :: largeFn.dom) = false := by decide +kernel
example : smallFn.callDomOk 2 largeFn.entry
    ((smallFn.pcOf 4, 2) :: largeFn.dom) = false := by decide +kernel
-- The link PC is inside the matching helper range, despite the bodies being disjoint.
example : smallFn.callDomOk ((0x40034f4e - smallFn.entry.toNat) / 2)
    largeFn.entry largeFn.dom = false := by decide +kernel
example : smallFn.callDomOk ((0x40034f38 - smallFn.entry.toNat) / 2)
    largeFn.entry largeFn.dom = false := by decide +kernel
example : smallFn.callDomOk 2 0x40034f46 [(0x40034f46, 12)] = false := by decide +kernel

private def wideSave : Seg := ⟨0x40034ef2, Fn.romHelper 0x40034ef2⟩

private def wideFn (entry : Word) : Fn :=
  let f := frameFn entry []
  let points := [⟨entry, f.romBody⟩, ⟨f.romSave, Fn.romHelper f.romSave⟩,
    ⟨f.romRestore, Fn.romHelper f.romRestore⟩].flatMap fun (s : Seg) =>
      let first := (s.base.toNat - entry.toNat) / 2
      ({ f with size := first + s.halves.size }).starts ⟨[s]⟩ s.halves.size first |>.getD []
  frameFn entry points

private def writeFlash : Fn := wideFn 0x40029994
private def tlsf : Fn := wideFn 0x4002c2f2
private def writePadded : Seg := ⟨writeFlash.entry - 2, #[1] ++ writeFlash.romBody ++ #[1]⟩
private def wideImage (body save : Seg) : Code :=
  ⟨[body, ⟨tlsf.entry, tlsf.romBody⟩, save, shared]⟩

example : writeFlash.romSave = 0x40034efa ∧ writeFlash.romRestore = 0x40034f32 := by decide +kernel
example : tlsf.romSave = 0x40034ef2 ∧ tlsf.romRestore = 0x40034f2e := by decide +kernel
example : writeFlash.pointsOk (wideImage writePadded wideSave) = true := by decide +kernel
example : tlsf.pointsOk (wideImage writePadded wideSave) = true := by decide +kernel
example : writeFlash.pointsOk (wideImage (⟨writePadded.base, writePadded.halves.set! 2 1⟩) wideSave) =
    false := by decide +kernel
example : writeFlash.pointsOk (wideImage writePadded (⟨wideSave.base, wideSave.halves.set! 8 1⟩)) =
    false := by decide +kernel
example : writeFlash.callDomOk 2 tlsf.entry tlsf.dom = true := by decide +kernel

end TypedTests.RV32U53
