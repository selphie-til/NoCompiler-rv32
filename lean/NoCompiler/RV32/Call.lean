import NoCompiler.RV32.Frame

/-
A callee's run inside its caller's: the composition lemma of a call (phase5-widening-design.md, U9b-1).
The counterpart of `Reach.bind` and `VerifiedImg.call` of NoCompiler/Step.lean and
NoCompiler/Spec.lean (RV64).

The callee `g` is verified under its own permission `Pg` (its stack region is `[sp - stack_g, sp)`
for the sp at the call, its ranges are what its signature lends), and the caller runs under `P`.
A callee's run is a run of the caller when `Pg` nests in `P` (`Perm.Nest`: the callee's ranges and
stack region lie inside the caller's) and the callee's code is inside the caller's region. Two
things are not the same in the two relations, and both come down to the stack:

* `Step c Pg` is `Step c P` (`Step.nest_up`): the accesses allowed by `Pg` are allowed by `P`; the
  sp an instruction leaves is inside `Pg`'s bounds, so inside `P`'s; and the bytes `Pg` lets an sp
  change put below sp, or bring from below it (`Perm.lost`, `Perm.gained`), are among those `P`
  lets it.
* A `Step c P` from a state of the callee's run is a `Step c Pg` (`Step.nest_down`), which is what
  `Reach` needs, since `Reach` quantifies over every successor in the bigger relation. The havoc of
  `P` may free more bytes than `Pg`'s unless the sp stays between `Pg`'s bounds, which holds for
  every state of `Pg`'s run (`Step` requires `spOk`) and for its entry (`stack ≤ sp`); between these
  bounds `lost` and `gained` are the same sets for the two permissions.

The `spOk` of the callee is also the caller's (`Nest.spOk`), so a callee's step is a caller's step
under the bound the caller has.

Not part of the trusted base: the definitions a reader checks are in RV32/Step.lean and
RV32/Spec.lean; everything here is proved from them.
-/
namespace NoCompiler.RV32

/-! ## Regions inside regions -/

namespace Region
/-- `r` lies inside `r'`. -/
def within (r r' : Region) : Prop := (r.base - r'.base).toNat + r.size ≤ r'.size

theorem covers_of_within {r r' : Region} {a : Word} {n : Nat} (h : r.covers a n)
    (hw : r.within r') : r'.covers a n := by
  unfold covers within at *
  have e : a - r'.base = (a - r.base) + (r.base - r'.base) := by bv_omega
  rw [e, BitVec.toNat_add]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) n) (by omega)

theorem mem_of_within {r r' : Region} {x : Word} (h : r.mem x) (hw : r.within r') : r'.mem x := by
  have hc : r.covers x 1 := by unfold covers; unfold mem at h; omega
  have := covers_of_within hc hw
  unfold covers at this; unfold mem; omega

/-- A region that does not reach 2^32 holds the words between its ends, as numbers. -/
theorem mem_iff {r : Region} (h : r.base.toNat + r.size ≤ 2 ^ 32) {x : Word} :
    r.mem x ↔ r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size := by
  unfold mem
  rw [BitVec.toNat_sub]
  have := x.isLt
  have := r.base.isLt
  omega
end Region

/-! ## A callee's permission inside its caller's -/

/-- The permission `Pg` of a callee fits in the caller's `P`: each of its ranges lies inside one
    of the caller's (a read-only one inside any, a writable one inside a writable one), and its
    stack region lies inside the caller's. Both stack regions stay below 2^32 (a region from
    `Spec.stackRegion` does when the stack fits below sp), so they are intervals of numbers. -/
structure Perm.Nest (Pg P : Perm) : Prop where
  rd : ∀ r ∈ Pg.rd, ∃ r' ∈ P.rd ++ P.wr, r.within r'
  wr : ∀ r ∈ Pg.wr, ∃ r' ∈ P.wr, r.within r'
  gStk : Pg.stk.base.toNat + Pg.stk.size < 2 ^ 32
  pStk : P.stk.base.toNat + P.stk.size < 2 ^ 32
  lo : P.stk.base.toNat ≤ Pg.stk.base.toNat
  hi : Pg.stk.base.toNat + Pg.stk.size ≤ P.stk.base.toNat + P.stk.size

namespace Perm

theorem top_toNat {P : Perm} (h : P.stk.base.toNat + P.stk.size < 2 ^ 32) :
    P.top.toNat = P.stk.base.toNat + P.stk.size := by
  unfold Perm.top
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable {Pg P : Perm}

theorem Nest.stk_mem (h : Pg.Nest P) {x : Word} (hm : Pg.stk.mem x) : P.stk.mem x := by
  rw [Region.mem_iff (by have := h.gStk; omega)] at hm
  rw [Region.mem_iff (by have := h.pStk; omega)]
  have := h.lo; have := h.hi
  omega

theorem Nest.stackAt (h : Pg.Nest P) {sp x : Word} (hs : Pg.stackAt sp x) : P.stackAt sp x :=
  ⟨h.stk_mem hs.1, hs.2⟩

theorem Nest.readableAt (h : Pg.Nest P) {sp x : Word} (hr : Pg.readableAt sp x) :
    P.readableAt sp x := by
  rcases hr with ⟨r, hr, hm⟩ | hs
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r', hr', hw⟩ := h.rd r hr
      exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
    · obtain ⟨r', hr', hw⟩ := h.wr r hr
      exact Or.inl ⟨r', List.mem_append_right _ hr', Region.mem_of_within hm hw⟩
  · exact Or.inr (h.stackAt hs)

theorem Nest.writableAt (h : Pg.Nest P) {sp x : Word} (hr : Pg.writableAt sp x) :
    P.writableAt sp x := by
  rcases hr with ⟨r, hr, hm⟩ | hs
  · obtain ⟨r', hr', hw⟩ := h.wr r hr
    exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
  · exact Or.inr (h.stackAt hs)

theorem Nest.instrOk (h : Pg.Nest P) {i : Instr} {s : State} (hok : InstrOk Pg i s) :
    InstrOk P i s := by
  cases i with
  | load op rd rs1 off => exact hok.imp_left fun hok j hj => h.readableAt (hok j hj)
  | store op rs1 rs2 off => exact hok.imp_left fun hok j hj => h.writableAt (hok j hj)
  | _ => trivial

/-- The sp bounds of the callee are the caller's. -/
theorem Nest.spOk (h : Pg.Nest P) {v : Word} (hv : Pg.spOk v) : P.spOk v := by
  unfold Perm.spOk at *
  rw [top_toNat h.gStk] at hv
  rw [top_toNat h.pStk]
  have := h.lo; have := h.hi
  omega

/-- Bytes the callee's sp change takes below sp are bytes the caller's does. -/
theorem Nest.lost (h : Pg.Nest P) {sp sp' x : Word} (hl : Pg.lost sp sp' x) : P.lost sp sp' x :=
  ⟨h.stackAt hl.1, fun hs => hl.2 ⟨hl.1.1, hs.2⟩⟩

/-- Bytes the callee's sp change brings from below sp are bytes the caller's does. -/
theorem Nest.gained (h : Pg.Nest P) {sp sp' x : Word} (hg : Pg.gained sp sp' x) :
    P.gained sp sp' x :=
  ⟨fun hs => hg.1 ⟨hg.2.1, hs.2⟩, h.stackAt hg.2⟩

/-- Between the callee's bounds, the caller's lost bytes are the callee's. -/
theorem Nest.lost_rev (h : Pg.Nest P) {sp sp' x : Word} (h1 : Pg.spOk sp) (h2 : Pg.spOk sp')
    (hl : P.lost sp sp' x) : Pg.lost sp sp' x := by
  unfold Perm.spOk at h1 h2
  rw [top_toNat h.gStk] at h1 h2
  obtain ⟨⟨hmx, hsx⟩, hn⟩ := hl
  have hlt : x.toNat < sp'.toNat := by
    rcases Nat.lt_or_ge x.toNat sp'.toNat with hlt | hge
    · exact hlt
    · exact absurd ⟨hmx, hge⟩ hn
  have hm : Pg.stk.mem x := by
    rw [Region.mem_iff (by have := h.gStk; omega)]
    omega
  exact ⟨⟨hm, hsx⟩, fun hs => by have := hs.2; omega⟩

/-- Between the callee's bounds, the caller's gained bytes are the callee's. -/
theorem Nest.gained_rev (h : Pg.Nest P) {sp sp' x : Word} (h1 : Pg.spOk sp) (h2 : Pg.spOk sp')
    (hg : P.gained sp sp' x) : Pg.gained sp sp' x := by
  unfold Perm.spOk at h1 h2
  rw [top_toNat h.gStk] at h1 h2
  obtain ⟨hn, hmx, hsx⟩ := hg
  have hlt : x.toNat < sp.toNat := by
    rcases Nat.lt_or_ge x.toNat sp.toNat with hlt | hge
    · exact hlt
    · exact absurd ⟨hmx, hge⟩ hn
  have hm : Pg.stk.mem x := by
    rw [Region.mem_iff (by have := h.gStk; omega)]
    omega
  exact ⟨fun hs => by have := hs.2; omega, hm, hsx⟩

end Perm

/-! ## The callee's steps are the caller's -/

/-- A step under the callee's permission is a step under the caller's. -/
theorem Step.nest_up {c : Code} {Pg P : Perm} {s s' : State} (hN : Pg.Nest P)
    (h : Step c Pg s s') : Step c P s s' := by
  cases h with
  | exec hf hok hx hsp hh =>
    exact .exec hf (hN.instrOk hok) hx (hN.spOk hsp)
      ⟨hh.regs, hh.pc, fun x h1 h2 => hh.mem x (fun hl => h1 (hN.lost hl)) (fun hg => h2 (hN.gained hg))⟩

/-- A step under the caller's permission from a state where the callee has a step, with the sp
    inside the callee's bounds, is the callee's step. -/
theorem Step.nest_down {c : Code} {Pg P : Perm} {s s₁ s' : State} (hN : Pg.Nest P)
    (hs : Pg.spOk (s.reg Reg.sp)) (h₁ : Step c Pg s s₁) (h' : Step c P s s') : Step c Pg s s' := by
  cases h₁ with
  | exec hf hok hx hsp hh =>
    cases h' with
    | exec hf' hok' hx' hsp' hh' =>
      rw [hf] at hf'
      cases hf'
      rw [hx] at hx'
      cases hx'
      exact .exec hf hok hx hsp ⟨hh'.regs, hh'.pc, fun x h1 h2 =>
        hh'.mem x (fun hl => h1 (hN.lost_rev hs hsp hl)) (fun hg => h2 (hN.gained_rev hs hsp hg))⟩

/-! ## Composition -/

/-- **Sequential composition across a call.** A run under the callee's permission `Pg` inside the
    callee's region `Dg`, started with sp inside the callee's bounds (`Perm.spOk`), continues
    under the caller's permission `P` inside the caller's region `D` (which holds `Dg`): from every
    way the callee's run ends, `k` finishes it. -/
theorem Reach.bind {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {s : State}
    (h : Reach c Pg Dg Q₁ s) (hN : Pg.Nest P) (hD : Dg.sub D) (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ s', Q₁ s' → Reach c P D Q₂ s') : Reach c P D Q₂ s := by
  induction h with
  | done hq => exact k _ hq
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    refine .step (hD _ hd) ⟨s₁, h₁.nest_up hN⟩ (fun s' h' => ?_)
    have h'' := Step.nest_down hN hsp h₁ h'
    obtain ⟨d, hf⟩ : ∃ d, c.fetch _ = some d := by
      cases h₁ with
      | exec hf => exact ⟨_, hf⟩
    obtain ⟨s₂, -, hspok, hh⟩ := Step.inv hf h''
    exact ih s' h'' (by simp only [State.reg, hh.regs]; exact hspok)

/-- **The call rule.** A verified callee, entered in state `s` under its precondition, inside a
    caller with region `D` (which holds the callee's) and permission `P` (which holds the
    callee's, `Perm.Nest`): the caller continues from every way the callee can end, knowing what
    `Done` says and that every byte the callee's permission does not let it write is as it was. -/
theorem VerifiedImg.call {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α} {P : Perm}
    {Q : State → Prop} {s : State} (hg : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).Nest P)
    (k : ∀ s', sp.Done a s s' → (∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) →
      Reach c P D Q s') : Reach c P D Q s :=
  Reach.bind (hg.frame a s he hpre) hN hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun s' ⟨_, hd, hm⟩ => k s' hd hm)

end NoCompiler.RV32
