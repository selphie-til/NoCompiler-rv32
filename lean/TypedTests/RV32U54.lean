import NoCompiler.RV32.Check

namespace TypedTests.RV32U54
open NoCompiler.RV32

-- ESP32-C61 rev 1.0 memset+0x2a through the linked jalr at +0x96.
private def fragment : Seg := ⟨0x400367b8, #[
  0x06b3,0x40c3,0x068a,0x0297,0x0000,0x9696,0x8067,0x00a6,
  0x0723,0x00b7,0x06a3,0x00b7,0x0623,0x00b7,0x05a3,0x00b7,
  0x0523,0x00b7,0x04a3,0x00b7,0x0423,0x00b7,0x03a3,0x00b7,
  0x0323,0x00b7,0x02a3,0x00b7,0x0223,0x00b7,0x01a3,0x00b7,
  0x0123,0x00b7,0x00a3,0x00b7,0x0023,0x00b7,0x8082,
  0xf593,0x0ff5,0x9693,0x0085,0x8dd5,0x9693,0x0105,0x8dd5,0xb761,
  0x9693,0x0027,0x0297,0x0000,0x9696,0x8286,0x80e7,0xfa86]⟩

private def advance : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    let d ← fragment.fetch s.pc
    advance n (← exec d.instr d.len s)

-- A concrete dispatch and store trace. The sentinel at the upper bound must survive.
private def trace (linked : Bool) (i : Nat) : Bool := Id.run do
  let count := if linked then 16 - i else i
  let link : Word := if linked then 0x40036828 else 0x42000000
  let initial : State := {
    pc := if linked then 0x40036818 else fragment.base
    regs := fun r => match r.val with
      | 1 => 0x42000000
      | 6 => 15
      | 11 => 0x5a
      | 12 | 15 => BitVec.ofNat 32 i
      | 14 => 0x40800000
      | _ => 0
    mem := fun _ => 0 }
  let some start := advance 5 initial | return false
  if start.pc != 0x40036804 - BitVec.ofNat 32 (4 * count) || start.reg 1 != link then
    return false
  let some last := advance (count+1) start | return false
  return last.pc == link && (List.range 17).all fun j =>
    last.mem (0x40800000 + BitVec.ofNat 32 j) == (if j < count then 0x5a else 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
example : (List.range 16).all (trace false) = true := by decide +kernel
example : (List.range 15).all (fun i => trace true (i+1)) = true := by decide +kernel
example : trace false 16 = false := by decide +kernel

-- Check the actual non-linking dispatch at +0x36 with the affine register type
-- supplied by its predecessor. Each store entry, and the return, needs an edge.
private def dispatchTy : Ty :=
  { regs := [(13, ⟨0x400367fa, [(-4, 0)]⟩)]
    facts := [.le (.lit 0) (.var 0), .le (.var 0) (.lit 15)] }

private def dispatchFn : Fn :=
  { sig := { params := [0], inRegs := [] }
    entry := fragment.base, size := fragment.halves.size
    regVar := [], fresh := 1
    types := (List.range 16).map fun n => (8 + 2 * n, dispatchTy) }

private def checkDispatch (f : Fn) (S : Ty) : Bool :=
  match fragment.fetch (f.pcOf 6) with
  | some d => f.ruleAt 6 S d
  | none => false

example : checkDispatch dispatchFn dispatchTy = true := by decide +kernel
example : checkDispatch { dispatchFn with types := dispatchFn.types.drop 1 } dispatchTy = false :=
  by decide +kernel
example : checkDispatch dispatchFn { dispatchTy with facts := [] } = false := by decide +kernel
example :
    let S : Ty := { regs := [(13, .lit 0x400367bf)], facts := [] }
    checkDispatch { dispatchFn with types := [(8, S)] } S = true := by decide +kernel

-- The linked prefix reuses actual PCs with an independent set of type points.
private def body : Fn := { dispatchFn with entry := 0x4003678e, size := 84 }
private def image (hs : Array Half) : Code := ⟨[⟨body.entry, hs⟩]⟩
private def linked : Fn :=
  let ks := (body.starts (image Fn.fillBytes) 84 0).getD []
  { body with size := 0x8000003c
              types := (ks ++ (List.range 13).map (fun i => 0x80000023 + 2*i)).map
                fun k => (k, dispatchTy) }

example : linked.pointsOk (image Fn.fillBytes) = true := by decide +kernel
example : linked.pointsOk (image (Fn.fillBytes.set! 74 1)) = false := by decide +kernel
example : linked.pointsOk (image (Fn.fillBytes.set! 77 1)) = false := by decide +kernel
example : linked.dom = [(0x4003678e, 168)] := by decide +kernel

private def land (k : Nat) (v : Int) : Option Nat := do
  let d ← (image Fn.fillBytes).fetch (linked.pcOf k)
  let S : Ty := { regs := [(13, .lit v), (1, .lit v)], facts := [] }
  return (← linked.fillSucc k S d).1

example : land 75 0x4003682c = some 0x80000023 := by decide +kernel
example : land 75 0x40036830 = none := by decide +kernel
example : land 0x8000003b 0x40036828 = some 77 := by decide +kernel
example : land 0x8000003b 0x4003682a = none := by decide +kernel
example : land 59 0x40036828 = none := by decide +kernel

end TypedTests.RV32U54
