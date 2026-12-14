import NoCompiler.RV32.Sound.Prog
import NoCompiler.RV32.Frame
import TypedTests.RV32Check

/-
Calls inside a closed set (phase5-widening-design.md, unit U9b): the composition lemma
(`VerifiedImg.call`, NoCompiler/RV32/Call.lean), the call rule of the checker (`Fn.callAfter`) and
`Prog.sound`, on hand-written parcels and on the real bytes of two functions of the ESP32-C61 fixture.

* `leaf5`, `caller`: `c.jal` to a leaf in a second segment of the image; the caller saves ra in its
  frame. `leaf5_call` applies the composition lemma itself to the leaf.
* `realtime_getres` (0x4200589c, flash) and `esp_system_get_time_resolution` (0x408002c4, IRAM): the
  caller zeroes a `timespec`'s two words, calls (`auipc ra` and `jalr ra` to a constant address),
  and stores the callee's result in the third word. Both meet their signatures, on an image of two
  segments that are 0x1c0000 bytes apart.

The signatures (the annotation language, written out):

    fn esp_system_get_time_resolution []
      out    a0: int(1000)
      stack  0

    fn realtime_getres [p]
      in     a0: int(p)
      borrow p ↦ bytes[12] rw
      where  4 ∣ p
      stack  16

The refused programs, each by one reason (`check = false`, or `Prog.ok = false`): a callee whose
stack does not fit in the caller's; a callee that does not restore s0 (the callee is checked, and
refused); a call to an address not in the table; sp not 16-aligned at the call; a callee whose
region meets the caller's.

Not part of the trusted base: nothing depends on this file.
-/
namespace TypedTests.RV32Call
open NoCompiler.RV32 TypedTests.RV32Check
open NoCompiler.Typed (Sig IExpr Constr Var Borrow Cap CapKind BytesCap Mode Field)

def a6 : Reg := 16
def s0r : Reg := 8

def p : IExpr := .var 0
def raV : IExpr := .var 2
def spV : IExpr := .var 3
def s0V : IExpr := .var 6

/-- `sp₀ - 16`: the variable of the entry sp, with `const = -16`. -/
def m16 : IExpr := ⟨-16, [(1, 3)]⟩

/-- The type after a call returns (`Fn.afterCall`): the `out` registers of the callee, the kept
    registers of the caller's type, the exit constraint a fact, the slots. -/
def callTy (S : Ty) (outs : List (Reg × IExpr)) (post : Constr) : Ty :=
  { regs := outs ++ S.regs.filter (fun q => preservedRegs.contains q.1), facts := post :: S.facts,
    certs := S.certs, slots := S.slots }

/-! ## The composition lemma -/

/-- A leaf in a second segment of the image: `c.li a0, 5`, `ret`. -/
def leaf5Sig : Sig := { params := [], inRegs := [], outRegs := [(a0, .lit 5)] }

def leaf5Types : List (Nat × Ty) :=
  let L0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
  [(0, L0), (1, L0.setReg a0 (.lit 5))]

def leaf5 : Fn :=
  { sig := leaf5Sig, entry := 0x42000040, size := 2, regVar := keptVars, types := leaf5Types,
    fresh := 30 }

/-- The caller: `addi sp, -16`, `c.swsp ra, 12(sp)`, `c.jal leaf5`, `c.lwsp ra, 12(sp)`,
    `c.addi sp, 16`, `ret`. -/
def callerSig : Sig := { params := [], inRegs := [], outRegs := [(a0, .lit 5)], stack := 16 }

def imgJal : Code :=
  ⟨[⟨0x42000000, #[0x1141, 0xc606, 0x2835, 0x40b2, 0x0141, 0x8082]⟩,
    ⟨0x42000040, #[0x4515, 0x8082]⟩]⟩

example : imgJal.fetch 0x42000004 = some ⟨.jal Reg.ra 60, 2⟩ := by decide
example : imgJal.fetch 0x42000040 = some ⟨.iop .addi a0 0 5, 2⟩ := by decide

def callerTypes : List (Nat × Ty) :=
  let T0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
  let F1 := T0.setReg Reg.sp m16
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := callTy F2 [(a0, .lit 5)] .tt
  let F4 := F3.setReg Reg.ra raV
  let F5 := { F4.setReg Reg.sp spV with slots := [] }
  [(0, T0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5)]

def callerWith (callees : List (Word × Sig × Dom)) (sig : Sig := callerSig) : Fn :=
  { sig := sig, entry := 0x42000000, size := 6, regVar := keptVars, types := callerTypes, fresh := 30,
    callees := callees }

def caller : Fn := callerWith [(0x42000040, leaf5Sig, [(0x42000040, 4)])]

theorem jal_prog : Prog.ok imgJal [caller, leaf5] = true := by decide +kernel

theorem caller_meets (T : TokEnv) :
    Meets imgJal caller.fullDom 0x42000000 T callerSig :=
  Prog.sound imgJal T [caller, leaf5] jal_prog caller (by simp)

theorem leaf5_meets (T : TokEnv) : Meets imgJal leaf5.fullDom 0x42000040 T leaf5Sig :=
  Prog.sound imgJal T [caller, leaf5] jal_prog leaf5 (by simp)

/-- info: 'TypedTests.RV32Call.caller_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms caller_meets

/-- The composition lemma applied to the leaf, with no checker: the leaf run under its own
    permission, inside a caller whose permission contains it, whose region holds the leaf's and
    which has no shared regions (`VerifiedImg.call`; `VerifiedImg.call_widen` is the case with them),
    is a run of the caller, and when it returns `a0 = 5` and the memory outside the leaf's stack
    region is as it was. -/
theorem leaf5_call (T : TokEnv) {P : Perm} {D : Dom} (s : State) (hD : Dom.sub [(0x42000040, 4)] D)
    (he : Entry [(0x42000040, 4)] 0x42000040 s)
    (hpre : (Sig.spec leaf5Sig T).pre (fun _ => 0, fun _ => []) s)
    (hN : ((Sig.spec leaf5Sig T).perm (fun _ => 0, fun _ => []) s).Nest P)
    (hsh : ∀ x, ¬ P.shMem x) :
    Reach imgJal P D (fun s' => s'.reg a0 = 5 ∧ s'.pc = s.reg Reg.ra ∧
      ∀ x, ¬ ((Sig.spec leaf5Sig T).perm (fun _ => 0, fun _ => []) s).writable x → s'.mem x = s.mem x) s :=
  VerifiedImg.call (leaf5_meets T) _ he hpre
    (by have := hpre.2.2.2.2.2.1; exact this) hD hN (fun x h => absurd h (hsh x))
    (fun s' hd hm => by
      obtain ⟨hpc, -, ι', F', -, hregs, -, -⟩ := hd
      refine .done ⟨?_, hpc, hm⟩
      have := hregs (a0, .lit 5) (by simp [leaf5Sig])
      unfold HasInt at this
      simp only [NoCompiler.Typed.IExpr.eval_lit] at this
      have h5 := (s'.reg a0).isLt
      apply BitVec.eq_of_toNat_eq
      show (s'.reg a0).toNat = 5
      omega)

/-! ### Refused -/

/-- The callee asks for a stack of 16 bytes, and the caller has used all of its own. -/
example : (callerWith [(0x42000040, { leaf5Sig with stack := 16 }, [(0x42000040, 4)])]).check imgJal
    = false := by decide +kernel

/-- No callee at the target. -/
example : (callerWith []).check imgJal = false := by decide +kernel

/-- A callee at another address. -/
example : (callerWith [(0x42000048, leaf5Sig, [(0x42000040, 4)])]).check imgJal = false := by
  decide +kernel

/-- A callee whose region meets the caller's. -/
example : (callerWith [(0x42000040, leaf5Sig, [(0x42000000, 4)])]).check imgJal = false := by
  decide +kernel

/-- A callee that does not restore s0 is refused itself (`c.li s0, 5; ret`), and so is the set. -/
def imgBadLeaf : Code :=
  ⟨[⟨0x42000000, #[0x1141, 0xc606, 0x2835, 0x40b2, 0x0141, 0x8082]⟩,
    ⟨0x42000040, #[0x4415, 0x8082]⟩]⟩

def badLeafTypes : List (Nat × Ty) :=
  let L0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
  [(0, L0), (1, L0.setReg s0r (.lit 5))]

def badLeaf : Fn :=
  { sig := { params := [], inRegs := [] }, entry := 0x42000040, size := 2, regVar := keptVars,
    types := badLeafTypes, fresh := 30 }

example : badLeaf.check imgBadLeaf = false := by decide +kernel

example : Prog.ok imgBadLeaf
    [callerWith [(0x42000040, { params := [], inRegs := [] }, [(0x42000040, 4)])]
      { params := [], inRegs := [], stack := 16 },
     badLeaf] = false := by decide +kernel

/-- A frame of `n` bytes, with the callee at 0x42000042: `addi sp, -n`, `c.swsp ra`, `c.jal`, `c.lwsp ra`,
    `addi sp, n`, `ret`. With `n = 32` sp is 16-aligned at the call and the function is accepted; with
    `n = 24` it is not, and the call is refused (nothing else differs). -/
def frameTypes (n : Int) (first : List Nat) : List (Nat × Ty) :=
  let T0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
  let F1 := T0.setReg Reg.sp ⟨-n, [(1, 3)]⟩
  let F2 := { F1 with slots := [(-4, raV)] }
  let F3 := callTy F2 [(a0, .lit 5)] .tt
  let F4 := F3.setReg Reg.ra raV
  let F5 := { F4.setReg Reg.sp spV with slots := [] }
  match first with
  | [i0, i1, i2, i3, i4, i5] => [(i0, T0), (i1, F1), (i2, F2), (i3, F3), (i4, F4), (i5, F5)]
  | _ => []

def imgAligned : Code :=
  ⟨[⟨0x42000000, #[0x1101, 0xce06, 0x2835 - 0x0, 0x40f2, 0x6105, 0x8082]⟩,
    ⟨0x42000040, #[0x4515, 0x8082]⟩]⟩

def callerAligned : Fn :=
  { sig := { callerSig with stack := 32 }, entry := 0x42000000, size := 6, regVar := keptVars,
    types := frameTypes 32 [0, 1, 2, 3, 4, 5], fresh := 30,
    callees := [(0x42000040, leaf5Sig, [(0x42000040, 4)])] }

example : Prog.ok imgAligned [callerAligned, leaf5] = true := by decide +kernel

/-- The same with a 24-byte frame: `addi sp, sp, -24` is 32 bits wide, so the calls sits at parcel 3. -/
def imgMisaligned : Code :=
  ⟨[⟨0x42000000, #[0x0113, 0xfe81, 0xca06, 0x2835, 0x40d2, 0x0113, 0x0181, 0x8082]⟩,
    ⟨0x42000042, #[0x4515, 0x8082]⟩]⟩

def callerMisaligned : Fn :=
  { sig := { callerSig with stack := 24 }, entry := 0x42000000, size := 8, regVar := keptVars,
    types := frameTypes 24 [0, 2, 3, 4, 5, 7], fresh := 30,
    callees := [(0x42000042, leaf5Sig, [(0x42000042, 4)])] }

example : imgMisaligned.fetch 0x42000006 = some ⟨.jal Reg.ra 60, 2⟩ := by decide

example : callerMisaligned.check imgMisaligned = false := by decide +kernel

/-! ## realtime_getres and esp_system_get_time_resolution (the ESP32-C61 fixture) -/

/-- The parcels are the output of `nocompiler safe disasm FILE --function NAME --lean`. The two
    functions are 0x1c0000 bytes apart: the first is in flash, the second in IRAM. -/
def espImg : Code :=
  ⟨[⟨0x4200589c#32, #[
      0x1141#16, 0xc422#16, 0xc606#16, 0x4781#16, 0x4801#16, 0xc11c#16, 0x2223#16, 0x0105#16,
      0x842a#16, 0xb097#16, 0xfe7f#16, 0x80e7#16, 0xa160#16, 0xc408#16, 0x40b2#16, 0x4422#16,
      0x4501#16, 0x0141#16, 0x8082#16]⟩,
    ⟨0x408002c4#32, #[0x0513#16, 0x3e80#16, 0x8082#16]⟩]⟩

example : espImg.fetch 0x420058ae = some ⟨.auipc Reg.ra 1042427, 4⟩ := by decide
example : espImg.fetch 0x420058b2 = some ⟨.jalr Reg.ra Reg.ra (-1514), 4⟩ := by decide
example : espImg.fetch 0x408002c4 = some ⟨.iop .addi a0 0 1000, 4⟩ := by decide

def resSig : Sig := { params := [], inRegs := [], outRegs := [(a0, .lit 1000)] }

def resTypes : List (Nat × Ty) :=
  let L0 : Ty := ⟨keptTy, [], .search, [], false, none⟩
  [(0, L0), (2, L0.setReg a0 (.lit 1000))]

def timeRes : Fn :=
  { sig := resSig, entry := 0x408002c4, size := 3, regVar := keptVars, types := resTypes, fresh := 30 }

/-- `fn realtime_getres [p]  in a0: int(p)  borrow p ↦ bytes[12] rw  where 4 ∣ p  stack 16`. -/
def getresSig : Sig :=
  { params := [0], inRegs := [(a0, p)], stack := 16, pre := .dvd 4 p,
    borrow := [{ cap := { kind := .bytes { base := p, len := .lit 12, mode := .rw } }, outFields := [] }] }

/-- The record. The two words of the `timespec` are zeroed (`a5`, `a6`), `s0` keeps `p` across the
    call, `ra` is the constant the `auipc` made, and the callee's `a0` is `1000`. -/
def getresTypes : List (Nat × Ty) :=
  let T0 : Ty := ⟨[(a0, p)] ++ keptTy, [], .search, [], false, none⟩
  let F1 := T0.setReg Reg.sp m16
  let F2 := { F1 with slots := [(-8, s0V)] }
  let F3 := { F2 with slots := [(-4, raV), (-8, s0V)] }
  let F4 := F3.setReg a5 (.lit 0)
  let F5 := F4.setReg a6 (.lit 0)
  let F6 := F5.setReg s0r p
  let F7 := F6.setReg Reg.ra (.lit 0x408008ae)
  let F8 := callTy F7 [(a0, .lit 1000)] .tt
  let F9 := F8.setReg Reg.ra raV
  let F10 := F9.setReg s0r s0V
  let F11 := F10.setReg a0 (.lit 0)
  let F12 := { F11.setReg Reg.sp spV with slots := [] }
  [(0, T0), (1, F1), (2, F2), (3, F3), (4, F4), (5, F5), (6, F5), (8, F5), (9, F6), (11, F7),
   (13, F8), (14, F8), (15, F9), (16, F10), (17, F11), (18, F12)]

def getres : Fn :=
  { sig := getresSig, entry := 0x4200589c, size := 19, regVar := keptVars, types := getresTypes,
    fresh := 30, callees := [(0x408002c4, resSig, [(0x408002c4, 6)])] }

theorem esp_prog : Prog.ok espImg [getres, timeRes] = true := by decide +kernel

theorem getres_meets (T : TokEnv) : Meets espImg getres.fullDom 0x4200589c T getresSig :=
  Prog.sound espImg T [getres, timeRes] esp_prog getres (by simp)

theorem timeRes_meets (T : TokEnv) : Meets espImg timeRes.fullDom 0x408002c4 T resSig :=
  Prog.sound espImg T [getres, timeRes] esp_prog timeRes (by simp)

/-- The two segments are apart, so some memory holds the image (`Code.Loaded` is not vacuous). -/
theorem esp_loaded : ∃ m, espImg.Loaded m := Code.exists_loaded espImg (by decide +kernel)

/-- info: 'TypedTests.RV32Call.esp_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms esp_loaded

/-- Segments that overlap, or that wrap around the address space, are not disjoint. -/
example : (Code.mk [⟨0x42000000, #[0x8082, 0x8082]⟩, ⟨0x42000002, #[0x8082]⟩]).Disjoint = false := by
  decide +kernel
example : (Code.mk [⟨0xfffffffe, #[0x8082, 0x8082]⟩]).Disjoint = false := by decide +kernel
example : imgJal.Disjoint = true := by decide +kernel

/-- info: 'TypedTests.RV32Call.getres_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms getres_meets

/-- info: 'TypedTests.RV32Call.timeRes_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms timeRes_meets

/-! ### An assumed callee (unit U9c)

`realtime_getres` is accepted with `esp_system_get_time_resolution` only assumed: `Prog.okA` takes
the callee's entry, signature and region from the list `A`, and `Prog.soundA` states the callee's
`Meets` as a hypothesis. The callee's bytes are a segment of the image (`espImg`), so the hypothesis
is a statement about real bytes, and it is not vacuous: the closed-set route proves it for the same
bytes (`timeRes_meets`), which discharges it. -/

def timeResAssumed : List (Word × Sig × Dom) := [(0x408002c4, resSig, [(0x408002c4, 6)])]

theorem assuming_ok : Prog.okA espImg timeResAssumed [getres] = true := by decide +kernel

theorem getres_assuming (T : TokEnv)
    (hA : ∀ p ∈ timeResAssumed, Meets espImg p.2.2 p.1 T p.2.1) :
    Meets espImg getres.fullDom getres.entry T getres.sig :=
  Prog.soundA espImg T timeResAssumed hA [getres] assuming_ok getres (by simp)

/-- The hypothesis holds for these bytes: the closed-set route proves the callee's `Meets`. -/
theorem timeRes_assumption (T : TokEnv) : ∀ p ∈ timeResAssumed, Meets espImg p.2.2 p.1 T p.2.1 := by
  intro p hp
  simp only [timeResAssumed, List.mem_singleton] at hp
  subst hp
  exact timeRes_meets T

/-- Discharging the hypothesis gives the closed-set result for the caller. -/
theorem getres_discharged (T : TokEnv) : Meets espImg getres.fullDom getres.entry T getres.sig :=
  getres_assuming T (timeRes_assumption T)

/-- Nothing assumed, a different signature, or a different region: not accepted. -/
example : Prog.okA espImg [] [getres] = false := by decide +kernel
example : Prog.okA espImg [(0x408002c4, { resSig with stack := 8 }, [(0x408002c4, 6)])] [getres] = false := by
  decide +kernel
example : Prog.okA espImg [(0x408002c4, resSig, [(0x408002c4, 4)])] [getres] = false := by decide +kernel
example : Prog.okA espImg [(0x408002c6, resSig, [(0x408002c4, 6)])] [getres] = false := by decide +kernel

/-- info: 'TypedTests.RV32Call.getres_assuming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms getres_assuming

/-- info: 'TypedTests.RV32Call.getres_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms getres_discharged

end TypedTests.RV32Call
