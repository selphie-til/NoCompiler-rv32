import NoCompiler.RV32.Sound.Entry
import NoCompiler.RV32.Adequacy

/-
The precondition of an accepted signature is satisfiable: `Meets` is not vacuous.

`Meets c D entry T σ` says that every entry state satisfying `σ`'s precondition runs well. If no
state satisfied the precondition (a constraint such as `0 < 0`), `Meets` would hold for any code,
and a proof of it would say nothing. `Fn.pre_sat` states the other half: for a record the
checker accepts, some state is an entry state (`Entry`) with the precondition (`Sig.spec σ T`'s
`pre`), for every meaning `T` of tokens, and the permission it gives (`Spec.perm`) is `Protected`
on the image: nothing the function may write is a byte of the code. `Protected` is the premise of
`VerifiedImg.hw`, and with read-write borrows it is a real condition (a capability whose range
covers the code satisfies the precondition and not `Protected`); the witness has to show it.

The witness is a `Wit`: a valuation of the parameters (a list of pairs, 0 for the rest), an sp
and an ra. The entry state it builds has `pc = entry`, ra and sp as given, each `in` register
holding its expression's value, and every byte 0. `Fn.satOk w` is a `Bool` made of finite and
integer tests, so `decide +kernel` settles it on a concrete witness; `Fn.pre_sat` turns it into the
precondition. What it avoids deciding is the quantifier over addresses: two regions of the address
space meet only if their integer intervals meet (`mem_int`, `mem_nat`; the ranges lie in the
address space and the image does not wrap), so `satOk` tests intervals: the ranges are clear of the
stack region, a read-write range is clear of every other range (`Separated`), every writable
range, every constant range (unit U15a: a shared region, whose bytes may change) and the stack region
are clear of the image (`Protected`), and (unit U14a) every range and the
stack region are clear of the peripheral window (`Sig.Pre`), and so is every segment of the image
(`Protected`: the window's bytes may change, `Perm.writable`).

`T` does not occur in the witness: the profile (`sigOk`) has no tokens and no heap capabilities,
so `Cap.valid` never reads it.

Not trusted: nothing here is read to believe a result; the statement of `pre_sat` (in the
generated module) is, and it is the one in the docs (docs/isa/trust.md, RV32).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val)

/-- A candidate entry state: the valuation of the parameters, the stack pointer and the return
    address. -/
structure Wit where
  vals : List (Nat × Int)
  sp : Word
  ra : Word

namespace Wit

/-- The valuation: the listed value (the first pair for the variable), else 0. -/
def val (w : Wit) : Val := fun x => ((w.vals.find? (·.1 == x)).map (·.2)).getD 0

/-- The entry state: `pc = entry`, ra and sp as given, each `in` register at its expression's value
    (the first for the register), every other register and every byte 0. -/
def state (w : Wit) (σ : Typed.Sig) (entry : Word) : State :=
  { regs := fun r =>
      if r = Reg.ra then w.ra else if r = Reg.sp then w.sp else
        match σ.inRegs.find? (fun p => p.1 == r) with
        | some p => BitVec.ofInt 32 (p.2.eval w.val)
        | none => 0
    pc := entry
    mem := fun _ => 0 }

theorem state_pc (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).pc = e := rfl

theorem state_ra (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).reg Reg.ra = w.ra := by
  simp [state, State.reg, Reg.ra]

theorem state_sp (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).reg Reg.sp = w.sp := by
  simp [state, State.reg, Reg.sp, Reg.ra]

end Wit

/-- No wrap-around: a word of the region `[y, y + n)` of the address space (`Region.mem`) lies in
    it as a natural number, when the region does not run past 2^32. -/
theorem mem_nat {x y : Word} {n : Nat} (hy : y.toNat + n ≤ 2 ^ 32) (h : (x - y).toNat < n) :
    y.toNat ≤ x.toNat ∧ x.toNat < y.toNat + n := by
  have hx := x.isLt
  have hy' := y.isLt
  rw [BitVec.toNat_sub] at h
  omega

namespace Fn
variable (f : Fn)

/-- Two capabilities that are byte ranges with disjoint integer intervals (an empty one is disjoint
    from anything) under `ι`. -/
def capsDisj (ι : Val) (a b : Typed.Cap) : Bool :=
  match a.kind, b.kind with
  | .bytes x, .bytes y =>
    decide (x.len.eval ι = 0 ∨ y.len.eval ι = 0 ∨ x.base.eval ι + x.len.eval ι ≤ y.base.eval ι ∨
      y.base.eval ι + y.len.eval ι ≤ x.base.eval ι)
  | _, _ => false

/-- A capability for `List.getD`, never read at an index in range. -/
def dummyCap : Typed.Cap := { kind := .token "" }

/-- The tests the witness has to pass (see the file comment): the `in` registers, the entry
    constraint, every capability's range in the address space and clear of the stack region, the
    stack below sp, sp 16-aligned, ra 2-aligned and outside the code; every read-write range
    disjoint from every other capability's; every segment of the image `img` not wrapping around
    the address space, and every read-write or constant range (unit U15a: its bytes may change,
    `Perm.writable`) and the stack region clear of each segment;
    every capability's range, the stack region and every segment clear of the peripheral window
    (`ioWindow`, `0x60000000` to `0x600CFFFF`). -/
def satOkIn (img : Code) (D : Dom) (w : Wit) : Bool :=
  let σ := f.sig
  let ι := w.val
  let s := w.state σ f.entry
  σ.inRegs.all (fun p => decide (((s.reg p.1).toNat : Int) % 2 ^ 32 = p.2.eval ι % 2 ^ 32)) &&
  σ.pre.eval ι &&
  σ.entryCaps.all (fun c => match c.kind with
    | .bytes x => decide (0 ≤ x.base.eval ι ∧ 0 ≤ x.len.eval ι ∧
        x.base.eval ι + x.len.eval ι ≤ 2 ^ 32)
    | .token _ => false) &&
  decide (σ.stack ≤ w.sp.toNat) &&
  σ.entryCaps.all (fun c => match c.kind with
    | .bytes x => decide (σ.stack = 0 ∨ x.len.eval ι = 0 ∨
        x.base.eval ι + x.len.eval ι ≤ (w.sp.toNat : Int) - σ.stack ∨
        (w.sp.toNat : Int) ≤ x.base.eval ι)
    | .token _ => false) &&
  decide (aligned w.sp 16) && decide (aligned w.ra 2) &&
  decide (¬ Dom.mem D w.ra) &&
  (List.range σ.entryCaps.length).all (fun i => (List.range σ.entryCaps.length).all (fun j =>
    i == j || !(σ.entryCaps.getD i dummyCap).exclusive ||
      capsDisj ι (σ.entryCaps.getD i dummyCap) (σ.entryCaps.getD j dummyCap))) &&
  img.segs.all (fun g => decide (g.base.toNat + 2 * g.halves.size ≤ 2 ^ 32)) &&
  σ.entryCaps.all (fun c => !(c.exclusive || Cap.constRange c) || match c.kind with
    | .bytes x => img.segs.all fun g =>
      decide (x.len.eval ι = 0 ∨ x.base.eval ι + x.len.eval ι ≤ (g.base.toNat : Int) ∨
        (g.base.toNat : Int) + 2 * g.halves.size ≤ x.base.eval ι)
    | .token _ => false) &&
  img.segs.all (fun g => decide (σ.stack = 0 ∨ w.sp.toNat ≤ g.base.toNat ∨
    g.base.toNat + 2 * g.halves.size + σ.stack ≤ w.sp.toNat)) &&
  σ.entryCaps.all (fun c => match c.kind with
    | .bytes x => decide (x.len.eval ι = 0 ∨ x.base.eval ι + x.len.eval ι ≤ 0x60000000 ∨
        0x600D0000 ≤ x.base.eval ι)
    | .token _ => false) &&
  decide (σ.stack = 0 ∨ w.sp.toNat ≤ 0x60000000 ∨ 0x600D0000 + σ.stack ≤ w.sp.toNat) &&
  img.segs.all (fun g => decide (g.base.toNat + 2 * g.halves.size ≤ 0x60000000 ∨
    0x600D0000 ≤ g.base.toNat))

/-- The witness's tests for the function's own region. -/
def satOk (img : Code) (w : Wit) : Bool := f.satOkIn img f.dom w

end Fn

/-- A word of the region `[B, B + N)` of a range inside the address space lies in it as an
    integer: no wrap-around. -/
theorem mem_int {B N : Int} (h0 : 0 ≤ B) (h1 : 0 ≤ N) (h2 : B + N ≤ 2 ^ 32) {x : Word}
    (h : (x - BitVec.ofInt 32 B).toNat < N.toNat) : B ≤ x.toNat ∧ (x.toNat : Int) < B + N := by
  have hy2 : (BitVec.ofInt 32 B).toNat = (B % 2 ^ 32).toNat := by simp [BitVec.toNat_ofInt]
  have a2 := mem_nat (x := x) (y := BitVec.ofInt 32 B) (n := N.toNat) (by rw [hy2]; omega) h
  rw [hy2] at a2
  have := x.isLt
  omega

/-- A borrowed capability of the profile, as `satOk` reads it. -/
theorem entryCap_shape {f : Fn} (hs : f.sigOk = true) {c : Typed.Cap} (hc : c ∈ f.sig.entryCaps) :
    c.guard = .tt ∧ ∃ x, c.kind = .bytes x ∧ x.heap = false ∧ x.fields = [] := by
  rw [entryCaps_eq hs] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hg, x, hk, hh, hf, -, -⟩ := cap_shape hs hb
  exact ⟨hg, x, hk, hh, hf⟩

/-- The footprint of a byte capability of the profile is its range. -/
theorem fp_bytes {ι : Val} {F : TokFp} {c : Typed.Cap} {x : Typed.BytesCap} (hg : c.guard = .tt)
    (hk : c.kind = .bytes x) (a : Word) :
    Cap.fp ι F c a ↔ (a - BitVec.ofInt 32 (x.base.eval ι)).toNat < (x.len.eval ι).toNat := by
  have hreg : Cap.regions ι F c = [BytesCap.region ι x] := by
    simp [Cap.regions, hg, hk, Typed.Constr.eval]
  unfold Cap.fp
  rw [hreg]
  simp [Region.mem, BytesCap.region]

/-- **The precondition of an accepted signature is satisfiable.** For an accepted record and a
    witness that passes `satOk`, some state is an entry state of the function (in the code region
    `Meets` uses) with the signature's precondition, for every meaning of tokens, and nothing the
    permission of that run lets the function write is a byte of the image `c` (`Protected`: the
    premise of `VerifiedImg.hw`). -/
theorem Fn.pre_sat_in (f : Fn) (c : Code) (T : TokEnv) (hchk : f.check c = true) (D : Dom) (w : Wit)
    (hw : f.satOkIn c D w = true) :
    ∃ (a : Typed.Val × TokFp) (s : State),
      Entry D f.entry s ∧ (Sig.spec f.sig T).pre a s ∧
        Protected c ((Sig.spec f.sig T).perm a s) := by
  unfold Fn.check at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hst, -⟩, -⟩, -⟩ := hchk
  have hs := (structOk_spec hst).1
  unfold Fn.satOkIn at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hregs, hpre⟩, hrng⟩, hstk⟩, hdis⟩, hsp⟩, hra⟩, hD⟩, hsep⟩, hwrap⟩, hprot⟩,
    hprotk⟩, hcio⟩, hsio⟩, hgio⟩ := hw
  have hy1 : (w.sp - BitVec.ofNat 32 f.sig.stack).toNat = w.sp.toNat - f.sig.stack := by
    have := w.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- a byte of the stack region, as a number
  have hstkn : ∀ x, (x - (w.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack →
      w.sp.toNat - f.sig.stack ≤ x.toNat ∧ x.toNat < w.sp.toNat := fun x hm => by
    have a1 := mem_nat (x := x) (y := w.sp - BitVec.ofNat 32 f.sig.stack) (n := f.sig.stack)
      (by have := w.sp.isLt; omega) hm
    rw [hy1] at a1
    omega
  have hrange : ∀ c' ∈ f.sig.entryCaps, ∀ x, c'.kind = .bytes x →
      0 ≤ x.base.eval w.val ∧ 0 ≤ x.len.eval w.val ∧ x.base.eval w.val + x.len.eval w.val ≤ 2 ^ 32 := by
    intro c' hc' x hk
    have := hrng c' hc'
    simpa [hk] using this
  refine ⟨(w.val, fun _ => []), w.state f.sig f.entry, ⟨Wit.state_pc .., ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Wit.state_ra]; exact hD
  · rw [Wit.state_ra]; exact hra
  · rw [Wit.state_sp]; exact hsp
  · show Sig.Pre f.sig T w.val (fun _ => []) _
    refine ⟨fun p hp => hregs p hp, hpre, fun c hc => ?_, fun i j hi hj hne hex x hx hy => ?_,
      fun c hc x hx => ?_, ?_⟩
    · obtain ⟨hg, x, hk, hh, hf⟩ := entryCap_shape hs hc
      have := hrng c hc
      rw [(cap_valid_iff hg hk hf hh)]
      simpa [hk] using this
    · -- separated: the range of a read-write capability meets no other
      have hm := hsep i hi j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some] at hm
      have hmi : f.sig.entryCaps[i] ∈ f.sig.entryCaps := List.getElem_mem hi
      have hmj : f.sig.entryCaps[j] ∈ f.sig.entryCaps := List.getElem_mem hj
      obtain ⟨hgi, xi, hki, -⟩ := entryCap_shape hs hmi
      obtain ⟨hgj, xj, hkj, -⟩ := entryCap_shape hs hmj
      have hne' : (i == j) = false := by simpa using hne
      simp only [hne', hex, Bool.false_or, Bool.not_true, Bool.false_eq_true, capsDisj, hki, hkj,
        decide_eq_true_eq] at hm
      rw [fp_bytes hgi hki] at hx
      rw [fp_bytes hgj hkj] at hy
      obtain ⟨ri0, ri1, ri2⟩ := hrange _ hmi xi hki
      obtain ⟨rj0, rj1, rj2⟩ := hrange _ hmj xj hkj
      have ai := mem_int ri0 ri1 ri2 hx
      have aj := mem_int rj0 rj1 rj2 hy
      omega
    · intro hmem
      obtain ⟨hg, b, hk, hh, hf⟩ := entryCap_shape hs hc
      have hr := hrng c hc
      have hd := hdis c hc
      simp only [hk, decide_eq_true_eq] at hr hd
      obtain ⟨r, hr', hrm⟩ := hx
      have hreg : Cap.regions w.val (fun _ => []) c = [BytesCap.region w.val b] := by
        simp [Cap.regions, hg, hk, Typed.Constr.eval]
      rw [hreg] at hr'
      have hr'' : r = BytesCap.region w.val b := List.mem_singleton.1 hr'
      subst hr''
      obtain ⟨h0, h1, h2⟩ := hr
      have hmem' : (x - (w.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack := by
        have := hmem
        simp only [Spec.stackRegion, Wit.state_sp, Region.mem] at this
        exact this
      have hrm' : (x - BitVec.ofInt 32 (b.base.eval w.val)).toNat < (b.len.eval w.val).toNat := hrm
      have hy1 : (w.sp - BitVec.ofNat 32 f.sig.stack).toNat = w.sp.toNat - f.sig.stack := by
        have := w.sp.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have a1 := mem_nat (x := x) (y := w.sp - BitVec.ofNat 32 f.sig.stack) (n := f.sig.stack)
        (by have := w.sp.isLt; omega) hmem'
      rw [hy1] at a1
      have a2 := mem_int h0 h1 h2 hrm'
      have := x.isLt
      omega
    · refine ⟨by rw [Wit.state_sp]; exact hstk, fun c hc x hx hio => ?_, fun x hx hio => ?_⟩
      · obtain ⟨hg, b, hk, -, -⟩ := entryCap_shape hs hc
        rw [fp_bytes hg hk] at hx
        obtain ⟨h0, h1, h2⟩ := hrange c hc b hk
        have a2 := mem_int h0 h1 h2 hx
        have a3 := ioMem_nat hio
        have hc' := hcio c hc
        simp only [hk, decide_eq_true_eq] at hc'
        omega
      · have hm : (x - (w.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack := by
          simpa only [Spec.stackRegion, Wit.state_sp, Region.mem] using hx
        have a1 := hstkn x hm
        have a3 := ioMem_nat hio
        omega
  · -- Protected: no byte the permission lets the run write is a byte of the image
    rintro x hx hcm
    obtain ⟨g, hgs, hcm'⟩ := hcm
    have hcm' : (x - g.base).toNat < 2 * g.halves.size := hcm'
    have ac := mem_nat (x := x) (y := g.base) (n := 2 * g.halves.size) (hwrap g hgs) hcm'
    -- a read-write or constant range: clear of every segment
    have hcap : ∀ c' ∈ f.sig.entryCaps, (c'.exclusive || Cap.constRange c') = true →
        ∀ r ∈ Cap.regions w.val (fun _ => []) c', ¬ r.mem x := by
      intro c' hcent hexc r hrc hrm
      obtain ⟨hg, b, hk, hh, hf⟩ := entryCap_shape hs hcent
      have hreg : Cap.regions w.val (fun _ => []) c' = [BytesCap.region w.val b] := by
        simp [Cap.regions, hg, hk, Typed.Constr.eval]
      rw [hreg] at hrc
      have hr'' : r = BytesCap.region w.val b := List.mem_singleton.1 hrc
      subst hr''
      have hrm' : (x - BitVec.ofInt 32 (b.base.eval w.val)).toNat < (b.len.eval w.val).toNat := hrm
      obtain ⟨h0, h1, h2⟩ := hrange c' hcent b hk
      have a2 := mem_int h0 h1 h2 hrm'
      have hp := hprot c' hcent
      simp only [hexc, Bool.not_true, Bool.false_or, hk, List.all_eq_true, decide_eq_true_eq] at hp
      have hp := hp g hgs
      omega
    rcases hx with ⟨r, hr, hrm⟩ | hrm | hio | ⟨r, hr, hrm⟩
    · change r ∈ Sig.writeRegions f.sig w.val (fun _ => []) at hr
      obtain ⟨c', hc', hrc⟩ := List.mem_flatMap.1 hr
      obtain ⟨hcent, hexc⟩ := List.mem_filter.1 hc'
      exact hcap c' hcent (by simp [hexc]) r hrc hrm
    · have hmem' : (x - (w.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack := by
        have := hrm
        simp only [Spec.perm, Spec.stackRegion, Wit.state_sp, Region.mem] at this
        exact this
      have hy1 : (w.sp - BitVec.ofNat 32 f.sig.stack).toNat = w.sp.toNat - f.sig.stack := by
        have := w.sp.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have a1 := mem_nat (x := x) (y := w.sp - BitVec.ofNat 32 f.sig.stack) (n := f.sig.stack)
        (by have := w.sp.isLt; omega) hmem'
      rw [hy1] at a1
      have := hprotk g hgs
      omega
    · have a3 := ioMem_nat hio
      have := hgio g hgs
      omega
    · change r ∈ Sig.sharedRegions f.sig w.val (fun _ => []) at hr
      obtain ⟨c', hc', hrc⟩ := List.mem_flatMap.1 hr
      obtain ⟨hcent, hcon⟩ := List.mem_filter.1 hc'
      exact hcap c' hcent (by simp [hcon]) r hrc hrm

/-- The same for the function's own region. -/
theorem Fn.pre_sat (f : Fn) (c : Code) (T : TokEnv) (hchk : f.check c = true) (w : Wit)
    (hw : f.satOk c w = true) :
    ∃ (a : Typed.Val × TokFp) (s : State),
      Entry [(f.entry, 2 * f.size)] f.entry s ∧ (Sig.spec f.sig T).pre a s ∧
        Protected c ((Sig.spec f.sig T).perm a s) :=
  f.pre_sat_in c T hchk f.dom w hw

end NoCompiler.RV32
