import NoCompiler.RV32.Step

/-
An executor for tests: the same `exec` and fetch that `HwStep` uses, run while
there is a step. Not part of the trusted base; no result is stated with it.

The run stops at the first state with no step: an instruction outside the
profile (for instance the all-zero parcel at a sentinel return address, or the
ECALL a test program ends with), a misaligned access, or when the fuel is used.
-/
namespace NoCompiler.RV32

def step? (s : State) : Option State :=
  if aligned s.pc 2 then (fetchMem s.mem s.pc).bind fun d => exec d.instr d.len s else none

theorem step?_sound {s s' : State} (h : step? s = some s') : HwStep s s' := by
  unfold step? at h
  split at h
  · rename_i hal
    cases hf : fetchMem s.mem s.pc with
    | none => rw [hf] at h; cases h
    | some d => rw [hf] at h; exact .exec hal hf h
  · cases h

def run : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    match step? s with
    | some s' => run n s'
    | none => s

end NoCompiler.RV32
