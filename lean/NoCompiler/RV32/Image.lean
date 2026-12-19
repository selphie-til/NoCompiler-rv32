import NoCompiler.RV32.Sem

/-
The code image as a list of segments (`Seg`, `Code`, RV32/Step.lean), and what a result about one
image says about another.

`Step c P` reads the image `c` only through `c.fetch` at the pc of the state it steps from. So a
run that stays inside a code region `D` cannot tell two images apart that fetch the same
instruction at every pc of `D` (`Step.iff_of_fetch`, `Reach.congr_fetch`, `Exec.congr_fetch`), and
`VerifiedImg` and `Meets` carry over from one to the other (`VerifiedImg.congr_fetch`,
`Meets.congr_fetch`: the image-agreement lemma of phase5-widening-design.md, U9a). A function is
checked on the image of its own segment; a caller that has the function and its callees in one
image, apart in memory, gets each callee's `Meets` for the combined image from this.

Agreement of the parcels is not enough, only agreement of `fetch`: the last parcel of `D` may be
the first half of a 32-bit instruction whose second half lies outside `D`, and `fetch` reads it
from the segment (`Seg.fetch`).

Not part of the trusted base: the definitions a reader checks are in RV32/Step.lean and
RV32/Spec.lean; everything here is proved from them.
-/
namespace NoCompiler.RV32

/-! ## Single-segment images and the fetch of a segment list -/

/-- The image of one segment. -/
def Code.single (base : Word) (halves : Array Half) : Code := ⟨[⟨base, halves⟩]⟩

/-- The image with parcel `i` of its first segment replaced (a one-segment image: the variants the
    tests check negative cases on). -/
def Code.setHalf (c : Code) (i : Nat) (p : Half) : Code :=
  match c.segs with
  | g :: rest => ⟨{ g with halves := g.halves.set! i p } :: rest⟩
  | [] => c

theorem Code.fetch_single (base : Word) (halves : Array Half) (pc : Word) :
    (Code.single base halves).fetch pc = Seg.fetch ⟨base, halves⟩ pc := by
  simp [Code.fetch, Code.single]

/-- The first segment that has an instruction at `pc` decides. -/
theorem Code.fetch_cons_of_some {g : Seg} {rest : List Seg} {pc : Word} {d : Decoded}
    (h : g.fetch pc = some d) : (Code.mk (g :: rest)).fetch pc = some d := by
  simp [Code.fetch, List.findSome?, h]

theorem Code.fetch_cons_of_none {g : Seg} {rest : List Seg} {pc : Word}
    (h : g.fetch pc = none) : (Code.mk (g :: rest)).fetch pc = (Code.mk rest).fetch pc := by
  simp [Code.fetch, List.findSome?, h]

theorem findSome?_eq_of_only {α β : Type} {f : α → Option β} {o : Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = none ∨ f x = o) → (o = none ∨ ∃ x ∈ l, f x = o) →
      l.findSome? f = o
  | [], _, ho => by
    rcases ho with rfl | ⟨x, hx, _⟩
    · rfl
    · cases hx
  | x :: rest, h, ho => by
    cases hx : f x with
    | some d =>
      have : o = some d := by
        rcases h x (List.mem_cons_self ..) with e | e
        · rw [hx] at e; cases e
        · rw [hx] at e; exact e.symm
      simp [List.findSome?, hx, this]
    | none =>
      simp only [List.findSome?, hx]
      refine findSome?_eq_of_only (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
      rcases ho with e | ⟨y, hy, hfy⟩
      · exact Or.inl e
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inl (hfy.symm.trans hx)
        · exact Or.inr ⟨y, hy', hfy⟩

/-- An image whose only segment that has an instruction at `pc` is `g` (a segment equal to `g`
    fetches what `g` does) fetches what `g` fetches. -/
theorem Code.fetch_eq_of_only {c : Code} {g : Seg} (hg : g ∈ c.segs) {pc : Word}
    (h : ∀ g' ∈ c.segs, g' ≠ g → g'.fetch pc = none) : c.fetch pc = g.fetch pc :=
  findSome?_eq_of_only (fun x hx => by
    by_cases e : x = g
    · exact Or.inr (by rw [e])
    · exact Or.inl (h x hx e)) (Or.inr ⟨g, hg, rfl⟩)

/-- Outside a segment it has no instruction. -/
theorem Seg.fetch_eq_none_of_not_mem {g : Seg} {pc : Word} (h : ¬ g.mem pc) : g.fetch pc = none := by
  unfold Seg.mem at h
  unfold Seg.fetch
  dsimp only
  split
  · have : g.halves[(pc - g.base).toNat / 2]? = none := by
      rw [Array.getElem?_eq_none_iff]
      omega
    rw [this]
    rfl
  · rfl

/-- On a region `D` that no other segment touches, the image fetches what the segment `g` does. -/
theorem Code.fetch_eq_of_disjoint {c : Code} {g : Seg} (hg : g ∈ c.segs) {D : Dom}
    (h : ∀ g' ∈ c.segs, g' ≠ g → ∀ pc, D.mem pc → ¬ g'.mem pc) :
    ∀ pc, D.mem pc → c.fetch pc = g.fetch pc :=
  fun pc hpc => Code.fetch_eq_of_only hg fun g' hg' hne =>
    Seg.fetch_eq_none_of_not_mem (h g' hg' hne pc hpc)

/-! ## Images that agree on `D` -/

/-- A step from `s` does not depend on the image, as long as the image fetches the same at the pc
    of `s`. -/
theorem Step.iff_of_fetch {c c' : Code} {P : Perm} {s s' : State}
    (h : c.fetch s.pc = c'.fetch s.pc) : Step c P s s' ↔ Step c' P s s' := by
  constructor
  · intro hs
    cases hs with
    | exec hf hok hx hsp hh => exact .exec (h.symm.trans hf) hok hx hsp hh
  · intro hs
    cases hs with
    | exec hf hok hx hsp hh => exact .exec (h.trans hf) hok hx hsp hh

/-- `Reach` carries over to an image that fetches the same at every pc of `D`. -/
theorem Reach.congr_fetch {c c' : Code} {P : Perm} {D : Dom} {Q : State → Prop}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) {s : State} (hr : Reach c P D Q s) :
    Reach c' P D Q s := by
  induction hr with
  | done hq => exact .done hq
  | step hd hex _ ih =>
    refine .step hd ?_ fun s' h' => ih s' ((Step.iff_of_fetch (h _ hd)).2 h')
    obtain ⟨s', hs⟩ := hex
    exact ⟨s', (Step.iff_of_fetch (h _ hd)).1 hs⟩

theorem Exec.congr_fetch {c c' : Code} {P : Perm} {D : Dom} {Q : State → Prop}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) {s : State} (hr : Exec c P D Q s) :
    Exec c' P D Q s :=
  Reach.congr_fetch h hr

/-- **The image-agreement lemma.** A function verified on one image is verified, with the same code
    region, entry and specification, on every image that fetches the same instruction at every pc
    of the region. -/
theorem VerifiedImg.congr_fetch {α : Type} {c c' : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) (hv : VerifiedImg c D entry sp) :
    VerifiedImg c' D entry sp :=
  fun a s he hpre => Exec.congr_fetch h (hv a s he hpre)

/-- The same for `Meets`. -/
theorem Meets.congr_fetch {c c' : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) (hm : Meets c D entry T σ) :
    Meets c' D entry T σ :=
  VerifiedImg.congr_fetch h hm

/-- A function verified on the image of its own segment is verified on any image that holds the
    segment and has no other segment that overlaps the function's code region. This is how a
    function checked alone is put together with its caller or callees in one image. -/
theorem Meets.of_seg {g : Seg} {c : Code} (hg : g ∈ c.segs) {D : Dom} {entry : Word} {T : TokEnv}
    {σ : Typed.Sig} (h : ∀ g' ∈ c.segs, g' ≠ g → ∀ pc, D.mem pc → ¬ g'.mem pc)
    (hm : Meets ⟨[g]⟩ D entry T σ) : Meets c D entry T σ :=
  Meets.congr_fetch (fun pc hpc => (Code.fetch_single g.base g.halves pc).trans
    (Code.fetch_eq_of_disjoint hg h pc hpc).symm) hm

/-! ## Disjoint segments: the image can be in memory -/

/-- The byte ranges of two segments are apart: neither runs past 2^32 and one ends at or before
    the start of the other. -/
def Seg.apart (g h : Seg) : Bool :=
  decide (g.base.toNat + 2 * g.halves.size ≤ 2 ^ 32) && decide (h.base.toNat + 2 * h.halves.size ≤ 2 ^ 32) &&
    (decide (g.base.toNat + 2 * g.halves.size ≤ h.base.toNat) ||
      decide (h.base.toNat + 2 * h.halves.size ≤ g.base.toNat))

/-- Every segment is apart from the ones after it. -/
def Seg.allApart : List Seg → Bool
  | [] => true
  | g :: gs => gs.all (Seg.apart g) && Seg.allApart gs

/-- The segments of the image are pairwise apart (and none wraps around the address space). The
    generated module decides it, so that `Code.Loaded` has a model (`Code.exists_loaded`). -/
def Code.Disjoint (c : Code) : Bool :=
  c.segs.all (fun g => decide (g.base.toNat + 2 * g.halves.size ≤ 2 ^ 32)) && Seg.allApart c.segs

/-- The byte of segment `g` at `x`, if `x` is one of its bytes: the low half of a parcel at an
    even offset, the high half at an odd one (little-endian). -/
def Seg.byteAt (g : Seg) (x : Word) : Option Byte :=
  let n := (x - g.base).toNat
  if n < 2 * g.halves.size then
    some (BitVec.ofNat 8 ((g.halves[n / 2]?.map (·.toNat)).getD 0 / 256 ^ (n % 2)))
  else none

/-- The memory that holds each segment's bytes, and 0 elsewhere. -/
def Code.image (c : Code) : Word → Byte := fun x => (c.segs.findSome? (·.byteAt x)).getD 0

theorem Seg.mem_nat {g : Seg} {x : Word} (hg : g.base.toNat + 2 * g.halves.size ≤ 2 ^ 32)
    (h : (x - g.base).toNat < 2 * g.halves.size) :
    g.base.toNat ≤ x.toNat ∧ x.toNat < g.base.toNat + 2 * g.halves.size := by
  have hx := x.isLt
  have hy := g.base.isLt
  rw [BitVec.toNat_sub] at h
  omega

theorem Seg.byteAt_eq_none_of_apart {g g' : Seg} (h : Seg.apart g g' = true) {x : Word}
    (hx : (x - g'.base).toNat < 2 * g'.halves.size) : g.byteAt x = none := by
  unfold Seg.apart at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a2 := Seg.mem_nat h2 hx
  unfold Seg.byteAt
  dsimp only
  rw [if_neg]
  intro hlt
  have a1 := Seg.mem_nat h1 hlt
  omega

theorem Code.findSome_byteAt : ∀ {l : List Seg}, Seg.allApart l = true → ∀ {g : Seg}, g ∈ l →
    ∀ {x : Word}, (x - g.base).toNat < 2 * g.halves.size → l.findSome? (·.byteAt x) = g.byteAt x
  | [], _, g, hg, _, _ => absurd hg List.not_mem_nil
  | g0 :: rest, h, g, hg, x, hx => by
    simp only [Seg.allApart, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hr
    · have : g.byteAt x ≠ none := by
        unfold Seg.byteAt; dsimp only; rw [if_pos hx]; simp
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 this
      simp [List.findSome?, hb]
    · rw [List.findSome?_cons, Seg.byteAt_eq_none_of_apart (h.1 g hr) hx]
      exact Code.findSome_byteAt h.2 hr hx

/-- **An image of disjoint segments can be in memory.** `Code.Loaded` is not a premise nothing
    satisfies: some memory holds every segment. -/
theorem Code.exists_loaded (c : Code) (h : c.Disjoint = true) : ∃ m, c.Loaded m := by
  unfold Code.Disjoint at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hap⟩ := h
  refine ⟨c.image, fun g hg i hi => ?_⟩
  have hwg := hw g hg
  have hi2 : 2 * i + 1 < 2 * g.halves.size := by omega
  have hlt : 2 * i + 1 < 2 ^ 32 := by omega
  have e0 : g.base + BitVec.ofNat 32 (2 * i) - g.base = BitVec.ofNat 32 (2 * i) := by bv_omega
  have e1 : g.base + BitVec.ofNat 32 (2 * i) + 1 - g.base = BitVec.ofNat 32 (2 * i + 1) := by bv_omega
  have n0 : (BitVec.ofNat 32 (2 * i)).toNat = 2 * i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have n1 : (BitVec.ofNat 32 (2 * i + 1)).toNat = 2 * i + 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have m0 : c.image (g.base + BitVec.ofNat 32 (2 * i)) = BitVec.ofNat 8 g.halves[i].toNat := by
    unfold Code.image
    rw [Code.findSome_byteAt hap hg (by rw [e0, n0]; omega)]
    unfold Seg.byteAt
    simp only [e0, n0, if_pos (show 2 * i < 2 * g.halves.size by omega)]
    have : 2 * i / 2 = i := by omega
    have : 2 * i % 2 = 0 := by omega
    simp [*, Array.getElem?_eq_getElem hi]
  have m1 : c.image (g.base + BitVec.ofNat 32 (2 * i) + 1) = BitVec.ofNat 8 (g.halves[i].toNat / 256) := by
    unfold Code.image
    rw [Code.findSome_byteAt hap hg (by rw [e1, n1]; omega)]
    unfold Seg.byteAt
    simp only [e1, n1, if_pos hi2]
    have : (2 * i + 1) / 2 = i := by omega
    have : (2 * i + 1) % 2 = 1 := by omega
    simp [*, Array.getElem?_eq_getElem hi]
  unfold read16
  simp only [readLE]
  rw [m0, m1]
  have hH := g.halves[i].isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

end NoCompiler.RV32
