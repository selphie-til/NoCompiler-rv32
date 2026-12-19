import NoCompiler.RV32.Step

open NoCompiler.RV32

-- Concrete execution tests only. The Rust test appends the ROM segments and
-- checks for each distinct entry pair. A missing fetch is never a return.
namespace RomFrames

def trace (c : Code) (stop : Word) : Nat → State → Nat → Option (State × Nat)
  | 0, _, _ => none
  | n + 1, s, low => do
    if s.pc == stop then return (s, low)
    let d ← c.fetch s.pc
    if let .store op rs _ off := d.instr then
      let addr := (ea s rs off).toNat
      guard ((s.reg 2).toNat ≤ addr ∧ addr + op.width ≤ 0x1000)
    let t ← exec d.instr d.len s
    trace c stop n t (min low (t.reg 2).toNat)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def args : List Reg := [10, 11, 12, 13, 14, 15, 16, 17]

def initial (pc : Word) : State :=
  { pc := pc, mem := fun _ => 0xa5
    regs := fun r => if r == 2 then 0x1000 else if r == 5 then 0x2004
      else BitVec.ofNat 32 (0x12340000 + 4 * r.val) }

def roundTrip (save restore : Code) (frame peak count : Nat) : Bool := Id.run do
  let [a] := save.segs | return false
  let [b] := restore.segs | return false
  let s := initial a.base
  let some (t, low) := trace save 0x2004 32 s 0x1000 | return false
  if !(args.all fun r => t.reg r == s.reg r) then return false
  if low != 0x1000 - peak || (t.reg 2).toNat != 0x1000 - frame then return false
  let regs := saved.take count
  if !(regs.zipIdx.all fun (r, i) =>
      readLE t.mem (BitVec.ofNat 32 (0x1000 - 4 * (i+1))) 4 == (s.reg r).toNat) then
    return false
  -- Destroy every saved register, including ra. Keep only the live frame.
  let u : State := { t with pc := b.base
                            regs := fun r => if regs.contains r then 0 else t.reg r
                            mem := fun a => if a.toNat < 0x1000 - frame then 0 else t.mem a }
  let some (v, _) := trace restore (s.reg 1) 32 u 0x1000 | return false
  return v.reg 2 == s.reg 2 && (saved ++ args).all fun r => v.reg r == s.reg r

end RomFrames
