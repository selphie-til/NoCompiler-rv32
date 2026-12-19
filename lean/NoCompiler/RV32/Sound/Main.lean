import NoCompiler.RV32.Sound.Stop
import NoCompiler.RV32.Sound.Rules
import NoCompiler.RV32.Sound.Sat
import NoCompiler.RV32.Stop

/-
**Soundness of the RV32 checker**: a function the checker accepts meets its signature on the code
image it was checked against (`RV32.Meets`, total: it terminates, never gets stuck, touches only
what the signature allows, and returns to the entry ra with sp, gp, tp and s0 to s11 as on entry).

The run is by `Core.Reach.wf` on the rank of `Core.Rank` (loops as intervals of the points, nested
or apart, each with a measure), after where the point is with respect to each tail (unit U16,
`Fn.tailRk`): every point steps to the return or to a point of smaller rank.

(Unit U20b) A function with stops (`Fn.stops`) meets its signature or reaches one of them
(`MeetsStop`, `Fn.check_sound_stop`): a point may also step to a stop (`stopOk`, `stop_sound`). A
function without stops meets its signature (`Fn.check_sound`, from the same proof by
`MeetsStop.nil_iff`). (Unit U20c) A callee may reach one of its stops, each of which is one of this
function's and outside `D` (`hcalls`): a call or tail call then leaves `D` at a stop of this function.

(Unit U23b) A `partial` function needs no measure on a backward edge to a loop head, so its points
need not lower the rank. Each point steps first (`point_step`), and from every successor the run
reaches the return, a stop or another point; `Core.ReachP.cycle` gives every prefix (`MeetsP`,
`Fn.check_soundP_in`). The total theorems take `isPartial = false`.

(Unit U23c) A callee may itself need not terminate. `point_step` states the run from each successor
by any `R` (`Runs`, RV32/Partial.lean): `Reach` for the total theorems, whose callees terminate, and
every prefix for `Fn.check_soundP_in`, whose callees meet their signatures without termination
(`MeetsP`, through `VerifiedImgP.callRuns`).
-/
namespace NoCompiler.RV32

open Typed in
private theorem fillSucc_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} {P : Perm} {k : Nat}
    {d : Decoded} {p : Nat × Ty} (h : Holds f ι0 S s ι)
    (hpc : s.pc = f.pcOf k) (hs : f.fillSucc k S d = some p) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧
      s1.reg Reg.sp = s.reg Reg.sp ∧ Lands f ι0 ι s1 [p] := by
  unfold Fn.fillSucc at hs
  split at hs
  · rename_i hf
    simp only [Fn.linkedFill, Bool.and_eq_true, beq_iff_eq] at hf
    have pc (j : Nat) : f.pcOf j = 0x4003678e + BitVec.ofNat 32 (2*j) := by
      simp [Fn.pcOf, Fn.origin, hf.1.1, hf.1.2]
    split at hs
    · rename_i hg
      obtain ⟨rfl, hi, hl, hc⟩ := hg
      cases hs
      have hv : HasInt ι (0x4003682c : Word) (.lit 0x4003682c) := by simp [HasInt]
      have hr : s.reg 13 = 0x4003682c := (hasInt_of_litOf (fun _ _ hr => h.reg hr) hc).word_eq hv
      have hv' : HasInt ι (0x40036828 : Word) (.lit 0x40036828) := by simp [HasInt]
      rw [hi]
      refine ⟨trivial, (s.setReg 1 0x40036828).setPc (f.pcOf 0x80000023), ?_, ?_,
        ⟨_, List.mem_singleton_self _, rfl, ι, (h.setReg 1 (by decide) hv').setPc _, fun _ _ => rfl⟩⟩
      · simp only [exec, hr, hpc, pc, hl, jumpTo]
        rfl
      · rw [State.reg_setPc]; exact State.reg_setReg_ne s (by decide) _
    · split at hs
      · rename_i hg
        obtain ⟨-, hi, hc⟩ := hg
        cases hs
        have hv : HasInt ι (0x40036828 : Word) (.lit 0x40036828) := by simp [HasInt]
        have hr : s.reg Reg.ra = 0x40036828 := (hasInt_of_litOf (fun _ _ hr => h.reg hr) hc).word_eq hv
        rw [hi]
        refine ⟨trivial, s.setPc (f.pcOf 77), ?_, rfl,
          ⟨_, List.mem_singleton_self _, rfl, ι, h.setPc _, fun _ _ => rfl⟩⟩
        rw [exec_ret s _ (by change aligned (s.reg Reg.ra) 2; rw [hr]; decide), pc]
        change some (s.setPc (s.reg Reg.ra)) = _
        rw [hr]
        rfl
      · contradiction
  · contradiction

open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- A point of the function, its valuation, and the state there. -/
def At (f : Fn) (ι0 : Val) (a : Nat × Val) (s : State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f ι0 S s a.2

/-- (unit U16) Where a point is with respect to each tail: 0 inside it, 1 outside. -/
def Fn.tailRk (f : Fn) (k : Nat) : List Nat := f.tails.map fun T => if T.contains k then 0 else 1

/-- The rank of a point with its valuation: where it is with respect to the tails (U16), then
    `Core.rank` (the points are in the order of their indices). -/
def Fn.rk (f : Fn) (a : Nat × Val) : List Nat := f.tailRk a.1 ++ Core.rank f.spans f.size a.1 a.2

/-- An edge that leaves no tail and enters one lowers the tails' part of the rank: no entry goes
    up, the entered tail's goes from 1 to 0. -/
theorem tailRk_lex {f : Fn} {k k' : Nat}
    (hc : ∀ T ∈ f.tails, T.contains k = true → T.contains k' = true)
    (he : f.entersTail k k' = true) : List.Lex (· < ·) (f.tailRk k') (f.tailRk k) := by
  unfold Fn.entersTail at he
  unfold Fn.tailRk
  generalize f.tails = ts at hc he
  induction ts with
  | nil => cases he
  | cons T ts ih =>
    simp only [List.map_cons]
    have hT := hc T (List.mem_cons_self ..)
    by_cases h1 : T.contains k' = true ∧ T.contains k = false
    · simp only [h1.1, h1.2, ↓reduceIte, Bool.false_eq_true]
      exact .rel (by decide)
    · have e : (if T.contains k' then 0 else 1) = (if T.contains k then 0 else 1) := by
        cases hk : T.contains k <;> cases hk' : T.contains k' <;> simp_all
      rw [e]
      refine .cons (ih (fun T' hT' => hc T' (List.mem_cons_of_mem _ hT')) ?_)
      simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at he
      rcases he with he | he
      · exact absurd he h1
      · exact he

/-- An edge that leaves no tail and enters none keeps the tails' part of the rank. -/
theorem tailRk_eq {f : Fn} {k k' : Nat}
    (hc : ∀ T ∈ f.tails, T.contains k = true → T.contains k' = true)
    (he : f.entersTail k k' = false) : f.tailRk k' = f.tailRk k := by
  unfold Fn.entersTail at he
  unfold Fn.tailRk
  apply List.map_congr_left
  intro T hT
  have h1 := hc T hT
  have h2 := List.any_eq_false.1 he T hT
  cases hk : T.contains k <;> cases hk' : T.contains k' <;> simp_all

theorem spans_before {f : Fn} (hst : f.structOk = true) : f.spans.Pairwise Core.Span.Before := by
  obtain ⟨-, -, -, -, -, -, hpw, -⟩ := structOk_spec hst
  unfold Fn.spans
  exact List.pairwise_map.2 (hpw.imp fun h => by simpa [Core.Span.Before] using h)

/-- The measures read variables below `fresh` only. -/
theorem spans_meas {f : Fn} (hst : f.structOk = true) {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) : ∀ K ∈ f.spans, K.meas ι' = K.meas ι := by
  obtain ⟨-, -, -, -, -, hl, -⟩ := structOk_spec hst
  intro K hK
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  exact IExpr.eval_congr _ (fun x hx => h x ((hl L hL).2.2 x hx))

/-- An edge that lands at a successor gives a point of smaller rank. -/
theorem land_sound {f : Fn} (hst : f.structOk = true) {ι0 : Val} {k : Nat} (hk : k < f.size)
    {ι : Val} {outs : List (Nat × Ty)}
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (hi0 : ∀ p ∈ outs, f.edge (some k) p.2 p.1 = true) {s' : State} (hl : Lands f ι0 ι s' outs) :
    ∃ a', At f ι0 a' s' ∧ (f.sig.isPartial = false → Core.RankLt (f.rk a') (f.rk (k, ι))) := by
  obtain ⟨p, hp, hpc', ι', h', hlow⟩ := hl
  obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound (hi0 p hp)
  obtain ⟨hk', h'', hcl, hfwd, hback⟩ := edgeOk_sound hgv h' hok'
  have hm := spans_meas hst hlow
  refine ⟨(p.1, IExpr.upd ι' θ), ⟨hk', hpc', S'', hS'', h''⟩, fun hp => ?_⟩
  have hc : ∀ T ∈ f.tails, T.contains k = true → T.contains p.1 = true := by
    have := hcl k rfl
    unfold Fn.tailsClosed at this
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    intro T hT h1
    rcases this T hT with h | h
    · rw [h1] at h; cases h
    · exact h
  unfold Fn.rk
  refine ⟨by simp [Fn.tailRk, Core.rank_length], ?_⟩
  cases hen : f.entersTail k p.1
  · -- no tail entered: the tails' part stays, `Core.rank` goes down
    rw [tailRk_eq hc hen]
    apply Core.lex_prefix
    refine (Core.rank_lt (spans_before hst) hk hk' ?_ ?_).2
    · intro K hK hin hin' hlt
      rw [hfwd k rfl K hK hin hin' hlt, hm K hK]
    · intro hle
      rcases hback k rfl hle with h | ⟨K, hK, hh, hin, hmK'⟩
      · rw [hen] at h; cases h
      obtain ⟨h0, hlt⟩ := hmK' hp
      have hmK := hm K hK
      exact ⟨K, hK, hh, hin, show 0 ≤ K.meas ι by omega,
        show K.meas (IExpr.upd ι' θ) < K.meas ι by omega⟩
  · -- a tail entered (U16): the tails' part goes down
    exact Core.lex_append (tailRk_lex hc hen) (by simp [Fn.tailRk])

/-- The target of an accepted edge is a point of the function. -/
theorem edge_lt {f : Fn} {S : Ty} {k : Option Nat} {k' : Nat} (he : f.edge k S k' = true) :
    k' < f.size := by
  obtain ⟨S', θ, -, hok⟩ := edge_sound he
  unfold Fn.edgeOk at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with hok | hok
  · unfold Fn.edgeOk0 Fn.edgeOkWith at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1
  · exact hok.1

/-- A call instruction's only successor is the next instruction, typed by the type after the call. -/
private theorem succsUsing_call {f : Fn} {k : Nat} {S : Ty} {d : Decoded} {outs : List (Nat × Ty)}
    {bs : List Interval.Bound} {field : Nat → LdOp → Reg → IExpr → Option IExpr}
    (hc : d.instr.effect = Effect.call) (h : f.succsUsing bs k S d field = some outs) :
    ∃ S', f.callAfter k S d.instr = some S' ∧ outs = [(k + d.len / 2, S')] := by
  simp only [Fn.succsUsing, Fn.plan, hc, Effect.writesGp, Bool.false_eq_true, ↓reduceIte,
    Option.map_map, Function.comp_def] at h
  obtain ⟨S', hcall, hout⟩ := Option.map_eq_some_iff.mp h
  exact ⟨S', hcall, hout.symm⟩

theorem succs_call {f : Fn} {k : Nat} {S : Ty} {d : Decoded} {outs : List (Nat × Ty)}
    (hc : d.instr.effect = Effect.call) (h : f.succs k S d = some outs) :
    ∃ S', f.callAfter k S d.instr = some S' ∧ outs = [(k + d.len / 2, S')] :=
  succsUsing_call hc h

/-- (unit U23b) A run that does not start where `Q` holds starts with a step. -/
theorem Reach.first {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Reach c P D Q s) (hq : ¬ Q s) :
    InD D s ∧ (∃ s', Step c P s s') ∧ ∀ s', Step c P s s' → Reach c P D Q s' := by
  cases h with
  | done h => exact absurd h hq
  | step hd hex hk => exact ⟨hd, hex, hk⟩

/-- One point, first step (unit U23b): its instruction steps, and from every successor the run
    reaches the return, a stop (U20b), or a point, which has fewer parcels left unless the
    function is `partial`. A call runs the callee (`hcalls`: verified, with its region inside `D`,
    and each of its stops one of this function's and outside `D`, U20c); a tail call runs it and
    returns. (Unit U23c) The run from a successor is stated by `R` (`Runs`), and the callees by
    what they let a run stated by `R` do (`CalleeRuns`). -/
theorem point_step {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    (hDf : f.dom.sub D) (hstopD : ∀ t ∈ f.stops, ¬ f.fullDom.mem t → ¬ D.mem t)
    {s0 : State} {R : (State → Prop) → State → Prop}
    (hR : Runs c ((Sig.spec f.sig T).perm (ιp, F) s0) D R)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, CalleeRuns R ((Sig.spec f.sig T).perm (ιp, F) s0) Dg t (Sig.spec g T) Sg ∧
        ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hfc : f.FieldsClear (f.entryVal ιp s0) s0 ((Sig.spec f.sig T).perm (ιp, F) s0))
    (a : Nat × Val) (s : State) (hat : At f (f.entryVal ιp s0) a s) :
    InD D s ∧ (∃ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s') ∧
      ∀ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s' →
        R (fun s' => (¬ InD D s' ∧ (Sig.spec f.sig T).DoneOrStop f.stops (ιp, F) s0 s') ∨
            ∃ a', At f (f.entryVal ιp s0) a' s' ∧
              (f.sig.isPartial = false → Core.RankLt (f.rk a') (f.rk a))) s' := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  obtain ⟨hs, hrk, hn, hpf, -, -, -, hev, -⟩ := structOk_spec hst
  have hspv := spVar_some hrk
  have hgv := globFacts_vars hs
  have hd : InD D s := by unfold InD; rw [hpc]; exact hDf _ (Fn.pcOf_mem hst hk hS)
  have hi0 := hck k hk
  unfold Fn.instr at hi0
  rw [hS] at hi0
  -- a dead point (U11) is never reached
  have hdd : f.dead S = false := by
    cases hd : f.dead S
    · rfl
    · exact (h.not_dead hd).elim
  dsimp only [Fn.instrAt] at hi0
  rw [hdd, Bool.or_false] at hi0
  cases hf : c.fetch (f.pcOf k) with
  | none => rw [hf] at hi0; cases hi0
  | some d =>
    rw [hf] at hi0
    simp only at hi0
    have hf' : c.fetch s.pc = some d := by rw [hpc]; exact hf
    have hlen := fetch_len hf'
    -- a tail call (U12) returns from this function
    cases htl : f.tailOk k S d.instr
    case true =>
      have hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat := fun x hx => by
        rw [h.prot x (spVar_protected hx)]
        have := entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
        simpa using this
      obtain ⟨-, hex, hk⟩ := tail_sound hst he hpre hsp hspv hpf hgv hfc h hpc hf' hd hR hcalls htl
      exact ⟨hd, hex, fun s' h' => hR.mono (fun _ hq => .inl hq) (hk s' h')⟩
    -- a stop (U20b): the run leaves the region at the stop's entry
    cases hso : f.stopOk k S d.instr
    case true =>
      have hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat := fun x hx => by
        rw [h.prot x (spVar_protected hx)]
        have := entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
        simpa using this
      obtain ⟨-, hex, hk⟩ := Reach.first (stop_sound hpre hsp hspv h hpc hf' hd hstopD hso)
        (fun hq => hq.1 hd)
      exact ⟨hd, hex, fun s' h' => hR.ofReach (Core.Reach.mono (fun _ hq => .inl hq) (hk s' h'))⟩
    rw [htl, hso, Bool.or_false, Bool.or_false] at hi0
    cases hfill : f.fillSucc k S d
    case some p =>
      rw [hfill] at hi0
      have hedge : ∀ q ∈ [p], f.edge (some k) q.2 q.1 = true := by
        intro q hq
        rw [List.mem_singleton] at hq
        subst q
        exact hi0
      have hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat := fun x hx => by
        rw [h.prot x (spVar_protected hx)]
        simpa using entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
      obtain ⟨hok, s1, hex, hsame, hl⟩ := fillSucc_sound (P := (Sig.spec f.sig T).perm (ιp, F) s0) h hpc hfill
      have hspok := spOk_same (P := (Sig.spec f.sig T).perm (ιp, F) s0) rfl hpre.2.2.2.2.2.1 h hsp hspv hsame
      refine ⟨hd, ⟨s1, .exec hf' hok hex hspok (Perm.Havoc.refl _ _ _)⟩, ?_⟩
      intro s' hst'
      obtain ⟨s2, hx2, -, hh⟩ := Step.inv hf' hst'
      rw [hex] at hx2; cases hx2
      have hsp0 : ∀ x, f.spVar = some x → f.entryVal ιp s0 x = (s0.reg Reg.sp).toNat :=
        fun x hx => (h.prot x (spVar_protected hx)).symm.trans (hsp x hx)
      exact hR.ofReach (.done (.inr (land_sound hst hk hgv hedge
        (lands_havoc_of_sp hsp0 hpre.2.2.2.2.2.1 (stk_clear hpre) hfc hsame hl s' hh))))
    simp only [hfill] at hi0
    unfold Fn.ruleAt at hi0
    split at hi0
    · -- the return
      rename_i hef
      have hi := effect_ret hef
      have hkept := kept_eq hst h (by unfold Fn.retOk at hi0; simp only [Bool.and_eq_true] at hi0; exact hi0.1)
      have hal : aligned (s.reg 1) 2 := by
        have : s.reg Reg.ra = s0.reg Reg.ra := hkept _ (List.mem_cons_self ..)
        show aligned (s.reg Reg.ra) 2
        rw [this]; exact he.retAligned
      have hx : exec d.instr d.len s = some (s.setPc (s.reg Reg.ra)) := by rw [hi]; exact exec_ret s _ hal
      have hspok : ((Sig.spec f.sig T).perm (ιp, F) s0).spOk ((s.setPc (s.reg Reg.ra)).reg Reg.sp) :=
        have hsp0 : s.reg Reg.sp = s0.reg Reg.sp := hkept _ (by decide)
        Spec.spOk_of_bounds rfl hpre.2.2.2.2.2.1 (by rw [State.reg_setPc, hsp0]; exact Nat.le_refl _)
          (by rw [State.reg_setPc, hsp0]; omega)
      refine ⟨hd, ⟨_, .exec hf' (by rw [hi]; trivial) hx hspok (Perm.Havoc.refl _ _ _)⟩, ?_⟩
      intro s' hst'
      refine hR.ofReach (.done ?_)
      obtain ⟨s1, hx1, -, hh⟩ := Step.inv hf' hst'
      rw [hx] at hx1; cases hx1
      -- the return leaves sp alone, so only the bytes of the peripheral window and of the shared
      -- regions are havoced, and the slots miss them
      have hsp0 : ∀ x, f.spVar = some x → f.entryVal ιp s0 x = (s0.reg Reg.sp).toNat := fun x hx => by
        have := entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
        simpa using this
      let u : State := { s with mem := s'.mem, csr := s'.csr }
      have hu : Holds f (f.entryVal ιp s0) S u ι :=
        (h.setPc (s.reg Reg.ra)).havoc_io hh rfl hsp0 hpre.2.2.2.2.2.1 (stk_clear hpre) hfc |>.of_regs
          (fun r => by simp only [State.reg, hh.regs, State.setPc, u]) rfl
      have e : s' = u.setPc (u.reg Reg.ra) := by
        obtain ⟨regs', pc', mem', csr'⟩ := s'
        have hr := hh.regs; have hp := hh.pc
        simp only [State.setPc] at hr hp
        simp only [State.setPc, State.reg, u, State.mk.injEq] at hr hp ⊢
        exact ⟨hr, hp, trivial, trivial⟩
      rw [e]
      have hr := ret_sound hst he hpre hu hi0
      exact .inl ⟨hr.1, .inl hr.2⟩
    · cases hsu : f.succsChecked k S d (fun (j, S') => f.edge (some k) S' j) with
      | none => rw [hsu] at hi0; cases hi0
      | some outs =>
        obtain ⟨hsu, hi0⟩ := succsChecked_spec hsu
        have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
          rw [h.prot y (param_protected hy)]; exact entryVal_param hn ιp s0 hy
        have hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat := fun x hx => by
          rw [h.prot x (spVar_protected hx)]
          have := entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
          simpa using this
        by_cases hcl : d.instr.effect = Effect.call
        · obtain ⟨S', hca, rfl⟩ := succsUsing_call hcl hsu
          have he' := hi0 _ (List.mem_singleton_self _)
          obtain ⟨_, _, hS', -⟩ := edge_sound he'
          have hdom := Fn.pcOf_mem hst (edge_lt he') hS'
          obtain ⟨-, hex, hk2⟩ := call_sound (F := F) rfl hsp he.sp hpre.2.2.2.2.2.1
              hpre.2.2.2.2.2.2.2
              (fun x hx => (stk_clear hpre x hx).2) (sh_clear_io hpre) hs (callerPerm_of_pre hs hpre) hι
              hspv hpf hgv hev hfc h hpc hf' hlen hd hdom hR hcalls hcl hca
          exact ⟨hd, hex, fun s' h' => hR.mono
            (fun s2 hl => hl.elim (fun hl => .inr (land_sound hst hk hgv hi0 hl))
              (fun hs2 => .inl ⟨hs2.1, .inr hs2.2⟩)) (hk2 s' h')⟩
        obtain ⟨hok, s1, hex, hspok, hlands⟩ :=
          succsUsing_sound hs hι (perm_caps hs T ιp F s0) rfl (wr_clear hpre) (stk_clear hpre) hsp he.sp
            hpre.2.2.2.2.2.1
            hspv hpf hgv hev hfc hpre.2.2.2.1 h hpc hlen hcl (chosenField_sound hs h) hsu
        refine ⟨hd, ⟨s1, .exec hf' hok hex hspok (Perm.Havoc.refl _ _ _)⟩, ?_⟩
        intro s' hst'
        obtain ⟨s2, hx2, -, hh⟩ := Step.inv hf' hst'
        rw [hex] at hx2; cases hx2
        exact hR.ofReach (.done (.inr (land_sound hst hk hgv hi0 (hlands s' hh))))

/-- One point: its instruction steps to the return, to a stop (U20b), or to a point with fewer
    parcels left. A call runs the callee (`hcalls`: verified, with its region inside `D`, and each
    of its stops one of this function's and outside `D`, U20c); a tail call runs it and returns.
    (Unit U23b) The function is not `partial`. -/
theorem point_sound {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    (hDf : f.dom.sub D) (hstopD : ∀ t ∈ f.stops, ¬ f.fullDom.mem t → ¬ D.mem t)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, MeetsStop c Dg t T g Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (hp : f.sig.isPartial = false)
    {s0 : State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hfc : f.FieldsClear (f.entryVal ιp s0) s0 ((Sig.spec f.sig T).perm (ιp, F) s0))
    (a : Nat × Val) (s : State) (hat : At f (f.entryVal ιp s0) a s) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D
      (fun s' => (¬ InD D s' ∧ (Sig.spec f.sig T).DoneOrStop f.stops (ιp, F) s0 s') ∨
        ∃ a', At f (f.entryVal ιp s0) a' s' ∧ Core.RankLt (f.rk a') (f.rk a)) s := by
  obtain ⟨hd, hex, hk⟩ := point_step hst hck hDf hstopD (Runs.reach c _ D)
    (fun t g Dg hl => let ⟨⟨Sg, hm, hSg⟩, hsub⟩ := hcalls t g Dg hl
      ⟨⟨Sg, VerifiedImgStop.callRuns hm hsub, hSg⟩, hsub⟩) he hpre hfc a s hat
  exact .step hd hex fun s' h' => Core.Reach.mono
    (fun _ hq => hq.imp id fun ⟨a', h1, h2⟩ => ⟨a', h1, h2 hp⟩) (hk s' h')

/-- What an accepted function gives at an entry state that meets its precondition: the conditions
    on the record, every instruction checked, the bytes of the fields clear of what may change by
    itself (unit U18a), and the entry point. -/
theorem Fn.check_start {f : Fn} {c : Code} {T : TokEnv} {D : Dom} (h : f.check c = true)
    {ιp : Val} {F : TokFp} {s0 : State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0) :
    f.structOk = true ∧ (∀ k < f.size, f.instr c k = true) ∧
      f.FieldsClear (f.entryVal ιp s0) s0 ((Sig.spec f.sig T).perm (ιp, F) s0) ∧
      ∃ a, At f (f.entryVal ιp s0) a s0 := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hst, hfo⟩, -⟩, hentry⟩, hinstr⟩ := h
  have hall : ∀ k < f.size, f.instr c k = true := by
    intro k _
    cases ht : f.tyAt k with
    | none => simp [Fn.instr, ht]
    | some S =>
      have hp : f.checkPoint c k S = true := hinstr (k, S) (Typed.lookup_mem ht)
      simp only [Fn.instr, ht]
      simp only [Fn.checkPoint, Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with hd | ok
      · simp [Fn.instrAt, hd.2]
      · exact ok
  have h0 := init_holds hst hpre
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  have hfc := fields_clear hs hfo hpre (h0.glob0 (globFacts_vars hs))
    (fun y hy => entryVal_param hn ιp s0 hy)
  obtain ⟨S0, θ, hS0, hok⟩ := edge_sound hentry
  obtain ⟨hk0, h1, -⟩ := edgeOk_sound (globFacts_vars hs) h0 hok
  exact ⟨hst, hall, hfc, (f.start, IExpr.upd (f.entryVal ιp s0) θ),
    ⟨hk0, by simpa using he.pc, S0, hS0, h1⟩⟩

/-- **Soundness of the RV32 checker, with stops** (unit U20b): an accepted function meets its
    signature or reaches one of its stops, for every meaning of tokens, on the code image it was
    checked against, inside any region `D` that holds its own parcels and those of the callees it
    calls, each of which meets its signature or reaches one of its stops there (unit U20c: each of
    those is one of this function's stops and outside `D`), and that holds no stop the function
    reaches (`hstopD`: none outside its full region is in `D`; `stopOk` keeps every stop it reaches
    outside the full region). (Unit U23b) The function is not `partial`. -/
theorem Fn.check_sound_stop_in (f : Fn) (c : Code) (T : TokEnv) {D : Dom} (hDf : f.dom.sub D)
    (hstopD : ∀ t ∈ f.stops, ¬ f.fullDom.mem t → ¬ D.mem t)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, MeetsStop c Dg t T g Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (h : f.check c = true) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c D f.entry T f.sig f.stops := by
  intro ⟨ιp, F⟩ s0 he hpre
  obtain ⟨hst, hinstr, hfc, a, hat⟩ := f.check_start h he hpre
  have hwf : WellFounded (InvImage Core.RankLt f.rk) := InvImage.wf f.rk Core.rankLt_wf
  exact Core.Reach.wf hwf (fun a s => At f (f.entryVal ιp s0) a s)
    (fun a s hat => point_sound hst hinstr hDf hstopD hcalls hp he hpre hfc a s hat) _ s0 hat

/-- **Soundness of the RV32 checker, without termination** (unit U23b): an accepted function, with
    the same regions and callees as `Fn.check_sound_stop_in`, meets its signature without
    termination (`MeetsP` with its stops): every prefix of every run is safe, and a run that leaves
    `D` has returned as the signature says or reached one of its stops. This holds whether or not
    the function is `partial`; only a `partial` one may have loops without a measure. (Unit U23c)
    Each callee need meet its signature only without termination (`MeetsP`), so a callee may be
    `partial` too. -/
theorem Fn.check_soundP_in (f : Fn) (c : Code) (T : TokEnv) {D : Dom} (hDf : f.dom.sub D)
    (hstopD : ∀ t ∈ f.stops, ¬ f.fullDom.mem t → ¬ D.mem t)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, MeetsP c Dg t T g Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (h : f.check c = true) : MeetsP c D f.entry T f.sig f.stops := by
  intro ⟨ιp, F⟩ s0 he hpre n
  obtain ⟨hst, hinstr, hfc, a, hat⟩ := f.check_start h he hpre
  exact Core.ReachP.cycle (fun s => ∃ a, At f (f.entryVal ιp s0) a s)
    (fun s ⟨a, ha⟩ =>
      let ⟨hd, hex, hk⟩ := point_step hst hinstr hDf hstopD (Runs.prefixes c _ D)
        (fun t g Dg hl => let ⟨⟨Sg, hm, hSg⟩, hsub⟩ := hcalls t g Dg hl
          ⟨⟨Sg, VerifiedImgP.callRuns hm hsub, hSg⟩, hsub⟩) he hpre hfc a s ha
      ⟨hd, hex, fun s' h' m => Core.ReachP.mono
        (fun _ hq => hq.imp id fun ⟨a', h1, _⟩ => ⟨a', h1⟩) (hk s' h' m)⟩) n s0 ⟨a, hat⟩

/-- **Soundness of the RV32 checker**: an accepted function without stops meets its signature, for
    every meaning of tokens, on the code image it was checked against, inside any region `D` that
    holds its own parcels and those of the callees it calls, each of which meets its signature
    there. -/
theorem Fn.check_sound_in (f : Fn) (c : Code) (T : TokEnv) {D : Dom} (hDf : f.dom.sub D)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) → Meets c Dg t T g ∧ Dg.sub D)
    (h : f.check c = true) (hns : f.stops = [] := by rfl)
    (hp : f.sig.isPartial = false := by rfl) : Meets c D f.entry T f.sig := by
  have hm := f.check_sound_stop_in c T hDf (fun t ht => by rw [hns] at ht; cases ht)
    (fun t g Dg hl => ⟨⟨[], MeetsStop.nil_iff.mpr (hcalls t g Dg hl).1,
      fun _ hx => absurd hx List.not_mem_nil⟩, (hcalls t g Dg hl).2⟩) h hp
  rw [hns] at hm
  exact MeetsStop.nil_iff.mp hm

/-- (unit U20b) A function that calls nothing meets its signature or reaches one of its stops, on
    its own region. -/
theorem Fn.check_sound_stop (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c f.dom f.entry T f.sig f.stops :=
  f.check_sound_stop_in c T (fun _ hx => hx) (fun _ _ hfull hd => hfull (f.dom_sub_fullDom _ hd))
    (fun t g Dg hl => by rw [hnc] at hl; cases hl) h hp

/-- (unit U23b) A function that calls nothing meets its signature without termination, or reaches
    one of its stops, on its own region. -/
theorem Fn.check_soundP (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) : MeetsP c f.dom f.entry T f.sig f.stops :=
  f.check_soundP_in c T (fun _ hx => hx) (fun _ _ hfull hd => hfull (f.dom_sub_fullDom _ hd))
    (fun t g Dg hl => by rw [hnc] at hl; cases hl) h

/-- A function that calls nothing and has no stops meets its signature on its own region. -/
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) (hns : f.stops = [] := by rfl)
    (hp : f.sig.isPartial = false := by rfl) : Meets c f.dom f.entry T f.sig :=
  f.check_sound_in c T (fun _ hx => hx) (fun t g Dg hl => by rw [hnc] at hl; cases hl) h hns hp

end NoCompiler.RV32
