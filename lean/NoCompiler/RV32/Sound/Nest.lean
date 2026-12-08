import NoCompiler.RV32.Call
import NoCompiler.RV32.Stop

/-
A callee lent bytes of its caller's stack (unit U22c, docs/rv32/u22-callee-cap-design.md (L3)): the
variant `Perm.NestAt` of `Perm.Nest` (RV32/Call.lean), and the call rule with it.

A range of the callee's permission may lie in the caller's stack region at or above the sp at the call,
which is the top of the callee's stack region (`Perm.top`), instead of inside a range of the caller.
Such a byte is not in the caller's `rd` or `wr`, so `Perm.Nest` does not hold. A callee's step is still
a caller's step:

* an access the callee's permission allows at sp `v` is one the caller's allows at `v`: while the callee
  runs, `v` is at most the callee's top (its `spOk`), so a lent byte `x ≥ top ≥ v` is a byte of the
  caller's stack region not below sp (`Perm.stackAt`). This is the one place the sp of the state matters,
  so `Step.nestAt_up` takes the callee's bound on it, which every state of the callee's run has;
* the sp bounds, the bytes an sp change moves across sp (`Perm.lost`, `Perm.gained`) and the shared bytes
  read only the stack regions and `sh`, which are those of `Perm.Nest`: the lemmas of RV32/Call.lean apply
  to the stack part (`NestAt.stk`);
* a lent byte is never moved across sp while the callee runs (it stays at or above every sp the callee
  may set), so the havoc of the caller's relation frees no lent byte.

Not part of the trusted base: the definitions a reader checks are in RV32/Step.lean and RV32/Spec.lean;
everything here is proved from them.
-/
namespace NoCompiler.RV32

/-- (unit U22c) The permission `Pg` of a callee fits in the caller's `P`, with bytes of the caller's
    stack lent: each range of `Pg` lies inside a range of the caller (a writable one inside a writable
    one), as for `Perm.Nest`, or each of its bytes is a byte of the caller's stack region at or above
    the top of `Pg`'s stack region (the sp at the call). The stack regions and the shared bytes are as
    for `Perm.Nest`. -/
structure Perm.NestAt (Pg P : Perm) : Prop where
  rd : ∀ r ∈ Pg.rd, (∃ r' ∈ P.rd ++ P.wr, r.within r') ∨
    ∀ y, r.mem y → P.stk.mem y ∧ Pg.top.toNat ≤ y.toNat
  wr : ∀ r ∈ Pg.wr, (∃ r' ∈ P.wr, r.within r') ∨
    ∀ y, r.mem y → P.stk.mem y ∧ Pg.top.toNat ≤ y.toNat
  gStk : Pg.stk.base.toNat + Pg.stk.size < 2 ^ 32
  pStk : P.stk.base.toNat + P.stk.size < 2 ^ 32
  lo : P.stk.base.toNat ≤ Pg.stk.base.toNat
  hi : Pg.stk.base.toNat + Pg.stk.size ≤ P.stk.base.toNat + P.stk.size
  sh : ∀ x, Pg.shMem x → P.shMem x

namespace Perm
variable {Pg P : Perm}

theorem Nest.toAt (h : Pg.Nest P) : Pg.NestAt P :=
  ⟨fun r hr => .inl (h.rd r hr), fun r hr => .inl (h.wr r hr), h.gStk, h.pStk, h.lo, h.hi, h.sh⟩

/-- The stack part of `Pg`: no range, no shared byte. What `Perm.Nest` says of it is what `NestAt`
    says of `Pg`'s stack region; the sp bounds and the bytes an sp change moves read only that. -/
def stkPart (Pg : Perm) : Perm := { rd := [], wr := [], stk := Pg.stk }

theorem NestAt.stk (h : Pg.NestAt P) : Pg.stkPart.Nest P :=
  ⟨fun _ hr => absurd hr List.not_mem_nil, fun _ hr => absurd hr List.not_mem_nil, h.gStk, h.pStk,
    h.lo, h.hi, fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil⟩

/-- A byte the callee may read at an sp within its bounds, the caller may read at that sp. -/
theorem NestAt.readableAt (h : Pg.NestAt P) {sp x : Word} (hs : Pg.spOk sp)
    (hr : Pg.readableAt sp x) : P.readableAt sp x := by
  have htop : sp.toNat ≤ Pg.top.toNat := hs.2
  rcases hr with ⟨r, hr, hm⟩ | hst
  · rcases List.mem_append.1 hr with hr | hr
    · rcases h.rd r hr with ⟨r', hr', hw⟩ | hy
      · exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
      · obtain ⟨h1, h2⟩ := hy x hm
        exact Or.inr ⟨h1, Nat.le_trans htop h2⟩
    · rcases h.wr r hr with ⟨r', hr', hw⟩ | hy
      · exact Or.inl ⟨r', List.mem_append_right _ hr', Region.mem_of_within hm hw⟩
      · obtain ⟨h1, h2⟩ := hy x hm
        exact Or.inr ⟨h1, Nat.le_trans htop h2⟩
  · exact Or.inr (h.stk.stackAt (Pg := Pg.stkPart) hst)

/-- A byte the callee may write at an sp within its bounds, the caller may write at that sp. -/
theorem NestAt.writableAt (h : Pg.NestAt P) {sp x : Word} (hs : Pg.spOk sp)
    (hr : Pg.writableAt sp x) : P.writableAt sp x := by
  have htop : sp.toNat ≤ Pg.top.toNat := hs.2
  rcases hr with ⟨r, hr, hm⟩ | hst
  · rcases h.wr r hr with ⟨r', hr', hw⟩ | hy
    · exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
    · obtain ⟨h1, h2⟩ := hy x hm
      exact Or.inr ⟨h1, Nat.le_trans htop h2⟩
  · exact Or.inr (h.stk.stackAt (Pg := Pg.stkPart) hst)

theorem NestAt.instrOk (h : Pg.NestAt P) {i : Instr} {s : State} (hs : Pg.spOk (s.reg Reg.sp))
    (hok : InstrOk Pg i s) : InstrOk P i s := by
  cases i with
  | load op rd rs1 off => exact hok.imp_left fun hok j hj => h.readableAt hs (hok j hj)
  | store op rs1 rs2 off => exact hok.imp_left fun hok j hj => h.writableAt hs (hok j hj)
  | csr op rd src c => exact hok
  | _ => trivial

end Perm

/-- A step under the callee's permission, from a state whose sp is within the callee's bounds, is a
    step under the caller's. -/
theorem Step.nestAt_up {c : Code} {Pg P : Perm} {s s' : State} (hN : Pg.NestAt P)
    (hs : Pg.spOk (s.reg Reg.sp)) (h : Step c Pg s s') : Step c P s s' := by
  cases h with
  | exec hf hok hx hsp hh =>
    exact .exec hf (hN.instrOk hs hok) hx (hN.stk.spOk (Pg := Pg.stkPart) hsp)
      ⟨hh.regs, hh.pc, fun x h1 h2 h3 h4 =>
        hh.mem x (fun hl => h1 (hN.stk.lost (Pg := Pg.stkPart) hl))
          (fun hg => h2 (hN.stk.gained (Pg := Pg.stkPart) hg)) h3 (fun hsh => h4 (hN.sh x hsh))⟩

/-- A step under the caller's permission from a state where the callee has a step, with the sp inside
    the callee's bounds and the caller's shared bytes among the callee's, is the callee's step. -/
theorem Step.nestAt_down {c : Code} {Pg P : Perm} {s s₁ s' : State} (hN : Pg.NestAt P)
    (hsh : ∀ x, P.shMem x → Pg.shMem x)
    (hs : Pg.spOk (s.reg Reg.sp)) (h₁ : Step c Pg s s₁) (h' : Step c P s s') : Step c Pg s s' := by
  cases h₁ with
  | exec hf hok hx hsp hh =>
    cases h' with
    | exec hf' hok' hx' hsp' hh' =>
      rw [hf] at hf'
      cases hf'
      rw [hx] at hx'
      cases hx'
      exact .exec hf hok hx hsp ⟨hh'.regs, hh'.pc, fun x h1 h2 h3 h4 =>
        hh'.mem x (fun hl => h1 (hN.stk.lost_rev (Pg := Pg.stkPart) hs hsp hl))
          (fun hg => h2 (hN.stk.gained_rev (Pg := Pg.stkPart) hs hsp hg)) h3 (fun hp => h4 (hsh x hp))⟩

/-- **Sequential composition across a call that lends stack bytes**: `Reach.bind` (RV32/Call.lean) with
    `Perm.NestAt`. -/
theorem Reach.bindAt {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {s : State}
    (h : Reach c Pg Dg Q₁ s) (hN : Pg.NestAt P) (hsh : ∀ x, P.shMem x → Pg.shMem x) (hD : Dg.sub D)
    (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ s', Q₁ s' → Reach c P D Q₂ s') : Reach c P D Q₂ s := by
  induction h with
  | done hq => exact k _ hq
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    refine .step (hD _ hd) ⟨s₁, h₁.nestAt_up hN hsp⟩ (fun s' h' => ?_)
    have h'' := Step.nestAt_down hN hsh hsp h₁ h'
    obtain ⟨d, hf⟩ : ∃ d, c.fetch _ = some d := by
      cases h₁ with
      | exec hf => exact ⟨_, hf⟩
    obtain ⟨s₂, -, hspok, hh⟩ := Step.inv hf h''
    exact ih s' h'' (by simp only [State.reg, hh.regs]; exact hspok)

/-- **The call rule of a callee with stops, lent stack bytes (unit U22c).** `VerifiedImgStop.call_widen`
    (RV32/Stop.lean) with `Perm.NestAt`. -/
theorem VerifiedImgStop.call_widenAt {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} {P : Perm} {Q : State → Prop} {s : State}
    (hg : VerifiedImgStop c Dg entry sp stops) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).NestAt P)
    (hX : ∀ x, (sp.perm a s).New P.sh x → (¬ ∃ r ∈ (sp.perm a s).rd ++ (sp.perm a s).wr, r.mem x) ∧
      ¬ (sp.perm a s).stk.mem x ∧ ¬ ioMem x)
    (k : ∀ s', (∃ u, (sp.perm a s).Agree P.sh u s' ∧ sp.DoneOrStop stops a s u ∧
      ∀ x, ¬ (sp.perm a s).writable x → u.mem x = s.mem x) → Reach c P D Q s') :
    Reach c P D Q s := by
  have hw := Reach.widen hX (hg.frame a s he hpre) s (Perm.Agree.refl s)
  refine Reach.bindAt hw ⟨hN.rd, hN.wr, hN.gStk, hN.pStk, hN.lo, hN.hi, fun x hx => ?_⟩
    (fun x hx => Perm.widen_shMem.2 (.inr hx)) hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun s' ⟨u, hag, _, hd, hm⟩ => k s' ⟨u, hag, hd, hm⟩)
  rcases Perm.widen_shMem.1 hx with h | h
  · exact hN.sh x h
  · exact h

end NoCompiler.RV32
