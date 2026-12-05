import NoCompiler.RV32.Sound.Entry

/-
Lemma 3 for RV32: `jalr x0, 0(ra)` at a point whose type passes `retOk` leaves the code with the
signature's exit conditions (`Spec.Done`): back at the entry ra, sp, gp, tp and s0 to s11 as on
entry, and the `out` registers and the exit constraint.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

theorem and_clear (x : Word) (h : x.toNat % 2 = 0) : x &&& ~~~1 = x := by
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero =>
    have : x[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [h]
    simp [this]
  | succ n => simp

/-- A return through an aligned ra links nothing and jumps to ra. -/
theorem exec_ret (s : State) (len : Nat) (h : aligned (s.reg 1) 2) :
    exec (.jalr 0 1 0) len s = some (s.setPc (s.reg 1)) := by
  have hr : (s.reg 1 + (0 : BitVec 12).signExtend 32) &&& ~~~1 = s.reg 1 := by
    have e : (0 : BitVec 12).signExtend 32 = 0 := by decide
    simpa [e] using and_clear (s.reg 1) h
  simp only [exec, State.setReg, hr, jumpTo]
  simp [h]

/-- The footprint of a capability of the signature depends on the parameters only. -/
theorem fp_params {f : Fn} (hs : f.sigOk = true) {ι ι' : Val}
    (h : ∀ y ∈ f.sig.params, ι y = ι' y) (F : TokFp) {c : Typed.Cap} (hc : c ∈ f.sig.entryCaps)
    (x : Word) : Cap.fp ι F c x ↔ Cap.fp ι' F c x := by
  rw [entryCaps_eq hs] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hg, y, hk, -, -, -, hbv, hlv⟩ := cap_shape hs hb
  have hreg : ∀ ι : Val, Cap.regions ι F b.cap = [BytesCap.region ι y] := by
    intro ι
    simp [Cap.regions, hg, hk, Typed.Constr.eval]
  have e : BytesCap.region ι y = BytesCap.region ι' y := by
    unfold BytesCap.region
    rw [eval_params hbv h, eval_params hlv h]
  unfold Cap.fp
  rw [hreg ι, hreg ι', e]

/-- A valuation that agrees with another on the parameters keeps the capabilities separated:
    they mention parameters only. -/
theorem separated_params {f : Fn} (hs : f.sigOk = true) {ι ι' : Val}
    (h : ∀ y ∈ f.sig.params, ι y = ι' y) {F : TokFp} (hsep : Separated ι F f.sig.entryCaps) :
    Separated ι' F f.sig.entryCaps := by
  intro i j hi hj hne hex x hx hy
  exact hsep i j hi hj hne hex x ((fp_params hs h F (List.getElem_mem hi) x).2 hx)
    ((fp_params hs h F (List.getElem_mem hj) x).2 hy)

/-- The kept registers hold their entry values where `retOk` says so. -/
theorem kept_eq {f : Fn} (hst : f.structOk = true) {ιp : Val} {s0 : State} {S : Ty} {s : State}
    {ι : Val} (h : Holds f (f.entryVal ιp s0) S s ι) (hk : f.keptOk S = true) :
    ∀ r ∈ keptRegs, s.reg r = s0.reg r := by
  unfold Fn.keptOk at hk
  obtain ⟨-, hrv, hn, -⟩ := structOk_spec hst
  intro r hr
  rw [← hrv] at hr
  obtain ⟨⟨r0, x0⟩, hp, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 hk _ hp
  simp only at this
  split at this
  · rename_i e he
    have hv := (h.reg he).congr' (ι' := ι) (e' := .var x0)
      (by have := h.entEq this; simpa using this)
    have hx : ι x0 = (s0.reg r0).toNat := by
      rw [h.prot x0 (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))]
      exact entryVal_reg hn ιp s0 hp
    exact hv.word_eq (hasInt_var ι _ x0 hx)
  · cases this

/-- The exit: at a state the type describes where `exitOk` holds, the signature's exit conditions
    (`Sig.Post`) hold, against the entry state `s0`. -/
theorem exit_sound {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : State} (hpre : Sig.Pre f.sig T ιp F s0)
    {S : Ty} {s : State} {ι : Val} (h : Holds f (f.entryVal ιp s0) S s ι)
    (hx : f.exitOk S = true) : Sig.Post f.sig T ιp F s0 s := by
  obtain ⟨hs, hrv, hn, -, hout, -⟩ := structOk_spec hst
  obtain ⟨-, -, hcaps, hsep, -⟩ := hpre
  obtain ⟨-, -, -, -, -, hor, hpv, hov⟩ := sigOk_spec hs
  unfold Fn.exitOk at hx
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at hx
  obtain ⟨hθ, ho, hpost⟩ := hx
  -- the exit conditions, under the entry valuation extended at the `out` variables
  generalize hθdef : (Fn.heur S).instantiate f.outHeur f.sig.outVars = θ at hθ ho hpost
  have hθo : ∀ p ∈ θ, p.1 ∈ f.sig.outVars := fun p hp => by simpa using hθ p hp
  let ι' : Val := fun x => if x ∈ f.sig.outVars then IExpr.upd ι θ x else ιp x
  have hpar : ∀ y ∈ f.sig.params, IExpr.upd ι θ y = ι' y := by
    intro y hy
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp only [ι', hny, ↓reduceIte]
    rw [Typed.upd_of_not_mem (fun p hp e => hny (by rw [← e]; exact hθo p hp))]
    rw [h.prot y (param_protected hy)]
    exact entryVal_param hn ιp s0 hy
  have hscope : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) →
      e.eval (IExpr.upd ι θ) = e.eval ι' := fun e hv => Typed.IExpr.eval_congr e (fun y hy => by
        rcases hv y hy with hy | hy
        · exact hpar y hy
        · simp [ι', hy])
  have hpar' : ∀ y ∈ f.sig.params, ι' y = ιp y := fun y hy => by
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp [ι', hny]
  refine ⟨ι', F, fun x hx => by simp [ι', hx], ?_, ?_, ?_, ?_, ?_, fun r hr _ => hr⟩
  · intro p hp
    have := ho p hp
    split at this
    · rename_i v hv
      have h1 := (h.reg hv).congr' (ι' := IExpr.upd ι θ) (e' := p.2)
        (by have := h.entEq this; simpa using this)
      exact h1.of_eq (hscope _ (hor p hp))
    · cases this
  · have := h.ent hpost
    simp only [Constr.holds, Typed.Constr.eval_subst] at this
    unfold Constr.holds
    rw [← this]
    exact Typed.Constr.eval_congr _ (fun y hy => by
      rcases hpv y hy with hy | hy
      · exact (hpar y hy).symm
      · simp [ι', hy])
  · intro c hc
    rw [exitCaps_eq hs, entryCaps_eq hs] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hg, x, hk, hh, hf, -, hbv, hlv⟩ := cap_shape hs hb
    have hv := hcaps b.cap (by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩)
    rw [cap_valid_iff hg hk hf hh] at hv ⊢
    have e1 : x.base.eval ι' = x.base.eval ιp := eval_params hbv hpar'
    have e2 : x.len.eval ι' = x.len.eval ιp := eval_params hlv hpar'
    omega
  · rw [exitCaps_eq hs]
    exact separated_params hs (fun y hy => (hpar' y hy).symm) hsep
  · intro c hc; rw [fresh_nil hs] at hc; cases hc

theorem ret_sound {f : Fn} {D : Dom} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    {S : Ty} {s : State} {ι : Val} (h : Holds f (f.entryVal ιp s0) S s ι)
    (hr : f.retOk S = true) :
    ¬ InD D (s.setPc (s.reg Reg.ra)) ∧
      (Sig.spec f.sig T).Done (ιp, F) s0 (s.setPc (s.reg Reg.ra)) := by
  unfold Fn.retOk at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hk, hx⟩ := hr
  have hkept := kept_eq hst h hk
  have hpc : s.reg Reg.ra = s0.reg Reg.ra := hkept _ (List.mem_cons_self ..)
  exact ⟨by simp only [InD, State.setPc, hpc]; exact he.ret, by simp [State.setPc, hpc],
    fun r hr => hkept r (List.mem_cons_of_mem _ hr), exit_sound hst hpre (h.of_regs (s' := s.setPc _) (fun _ => rfl) rfl) hx⟩

end NoCompiler.RV32
