import NoCompiler.RV32.Sound.Rules

/-
The entry: what the checker's structural conditions give, the valuation that gives the kept
registers' variables their entry values, and the entry type's invariant.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### The structural conditions, unpacked -/

theorem sigOk_spec {f : Fn} (h : f.sigOk = true) :
    f.sig.borrow = [] ∧ f.sig.take = [] ∧ f.sig.give = [] ∧
    (∀ p ∈ f.sig.inRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params) ∧
    (∀ y ∈ f.sig.pre.vars, y ∈ f.sig.params) ∧
    (∀ p ∈ f.sig.outRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.post.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.outVars, y ∉ f.sig.params) := by
  unfold Fn.sigOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hb, ht, hg, -, hi, hpre, ho, hpost, -, hov⟩ := h
  exact ⟨hb, ht, hg, hi, hpre, ho, hpost, fun y hy => by simpa using hov y hy⟩

theorem structOk_spec {f : Fn} (h : f.structOk = true) :
    f.sigOk = true ∧ f.regVar.map (·.1) = keptRegs ∧ f.protectedVars.Nodup ∧
    (∀ x ∈ f.protectedVars, x < f.fresh) ∧ (∀ y ∈ f.sig.outVars, y ∉ f.protectedVars) ∧
    (∀ L ∈ f.loops, L.head ≤ L.last ∧ L.last < f.size ∧ ∀ x ∈ L.meas.vars, x < f.fresh) ∧
    f.loops.Pairwise (fun K L => K.head < L.head ∧ (K.last < L.head ∨ L.last ≤ K.last)) ∧
    f.entry.toNat % 2 = 0 ∧ 2 * f.size < 2 ^ 32 := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', and_assoc] at h
  obtain ⟨hs, hr, hn, hp, ho, hl, hpw, he, hsz⟩ := h
  exact ⟨hs, hr, hn, hp, fun y hy => by simpa using ho y hy, fun L hL => ⟨(hl L hL).1, (hl L hL).2.1,
    fun x hx => by simpa using (hl L hL).2.2 x hx⟩, hpw, he, hsz⟩

theorem param_protected {f : Fn} {x : Var} (h : x ∈ f.sig.params) : x ∈ f.protectedVars :=
  List.mem_append_left _ h

/-- The global facts mention parameters only. -/
theorem globFacts_vars {f : Fn} (hs : f.sigOk = true) :
    ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars := by
  obtain ⟨-, -, -, -, hpv, -⟩ := sigOk_spec hs
  intro p hp y hy
  simp only [Fn.globFacts, List.mem_singleton] at hp
  subst hp
  exact param_protected (hpv y hy)

theorem entryCaps_nil {f : Fn} (hs : f.sigOk = true) : f.sig.entryCaps = [] := by
  obtain ⟨hb, ht, -⟩ := sigOk_spec hs
  simp [Typed.Sig.entryCaps, hb, ht]

theorem exitCaps_nil {f : Fn} (hs : f.sigOk = true) : f.sig.exitCaps = [] := by
  obtain ⟨hb, -, hg, -⟩ := sigOk_spec hs
  simp [Typed.Sig.exitCaps, hb, hg]

theorem fresh_nil {f : Fn} (hs : f.sigOk = true) : f.sig.fresh = [] := by
  obtain ⟨hb, -, hg, -⟩ := sigOk_spec hs
  simp [Typed.Sig.fresh, hb, hg]

/-! ### The entry valuation -/

/-- The entry valuation: each kept register's variable is the register's entry value, every
    other variable as the signature's valuation `ιp` has it. -/
def Fn.entryVal (f : Fn) (ιp : Val) (s0 : State) : Val := fun x =>
  match f.regVar.find? (·.2 == x) with
  | some p => (s0.reg p.1).toNat
  | none => ιp x

theorem find_snd {l : List (Reg × Var)} (hn : (l.map (·.2)).Nodup) {p : Reg × Var} (hp : p ∈ l) :
    l.find? (·.2 == p.2) = some p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have hne : (q.2 == p.2) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hn.1 ⟨p, hp, e.symm⟩
      simp [hne, ih hn.2 hp]

theorem find_snd_none {l : List (Reg × Var)} {x : Var} (hx : x ∉ l.map (·.2)) :
    l.find? (·.2 == x) = none := by
  rw [List.find?_eq_none]
  intro p hp e
  exact hx (List.mem_map.2 ⟨p, hp, by simpa using e⟩)

theorem regVar_nodup {f : Fn} (h : f.protectedVars.Nodup) : (f.regVar.map (·.2)).Nodup :=
  (List.nodup_append.1 h).2.1

theorem entryVal_reg {f : Fn} (hn : f.protectedVars.Nodup) (ιp : Val) (s0 : State)
    {p : Reg × Var} (hp : p ∈ f.regVar) : f.entryVal ιp s0 p.2 = (s0.reg p.1).toNat := by
  simp [Fn.entryVal, find_snd (regVar_nodup hn) hp]

theorem entryVal_param {f : Fn} (hn : f.protectedVars.Nodup) (ιp : Val) (s0 : State)
    {x : Var} (hx : x ∈ f.sig.params) : f.entryVal ιp s0 x = ιp x := by
  have : x ∉ f.regVar.map (·.2) := fun hm =>
    (List.nodup_append.1 hn).2.2 x hx x hm rfl
  simp [Fn.entryVal, find_snd_none this]

theorem eval_params {f : Fn} {ι ι' : Val} {e : IExpr} (hv : ∀ y ∈ e.vars, y ∈ f.sig.params)
    (h : ∀ y ∈ f.sig.params, ι y = ι' y) : e.eval ι = e.eval ι' :=
  Typed.IExpr.eval_congr e (fun y hy => h y (hv y hy))

/-- The entry type describes the entry state. -/
theorem init_holds {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : State} (hpre : Sig.Pre f.sig T ιp F s0) :
    Holds f (f.entryVal ιp s0) f.initTy s0 (f.entryVal ιp s0) := by
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  obtain ⟨-, -, -, hi, hpv, -⟩ := sigOk_spec hs
  obtain ⟨hregs, hpr, -, -, -, -⟩ := hpre
  have hpar : ∀ y ∈ f.sig.params, ιp y = f.entryVal ιp s0 y := fun y hy =>
    (entryVal_param hn ιp s0 hy).symm
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun _ _ => rfl⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hregs p hp).of_eq (eval_params (hi p hp) hpar)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simp [HasInt, entryVal_reg hn ιp s0 hq]
  · simp [Fn.initTy] at hp
  · simp only [Fn.globFacts, List.mem_singleton] at hp
    subst hp
    exact (Typed.Constr.eval_congr _ (fun y hy => hpar y (hpv y hy))).symm.trans hpr

end NoCompiler.RV32
