import NoCompiler.RV32.Step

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

end TypedTests.RV32U53
