import NoCompiler.RV32.Sound.Ret

/-
**Soundness of the RV32 checker**: a function the checker accepts meets its signature on the code
image it was checked against (`RV32.Meets`, total: it terminates, never gets stuck, touches only
what the signature allows, and returns to the entry ra with sp, gp, tp and s0 to s11 as on entry).

Every edge goes to a later point, so the run is by `Core.Reach.wf` on the number of parcels left
(`size - k`): every point steps to the return or to a point with fewer left.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- A point of the function, its valuation, and the state there. -/
def At (f : Fn) (ι0 : Val) (a : Nat × Val) (s : State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f ι0 S s a.2

/-- The rank: the parcels left. -/
def Fn.rk (f : Fn) (a : Nat × Val) : Nat := f.size - a.1

theorem step_det {c : Code} {P : Perm} {s s' : State} {d : Decoded} (hf : c.fetch s.pc = some d)
    (h : Step c P s s') : exec d.instr d.len s = some s' := by
  cases h with
  | exec hf' _ hx => rw [hf] at hf'; cases hf'; exact hx

/-- One point: its instruction steps to the return, or to a point with fewer parcels left. -/
theorem point_sound {f : Fn} {c : Code} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : State} (he : Entry f.dom f.entry s0) (a : Nat × Val) (s : State)
    (hat : At f (f.entryVal ιp s0) a s) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) f.dom
      (fun s' => (¬ InD f.dom s' ∧ (Sig.spec f.sig T).Done (ιp, F) s0 s') ∨
        ∃ a', At f (f.entryVal ιp s0) a' s' ∧ f.rk a' < f.rk a) s := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  obtain ⟨hs, -, -, hpf, -, hev, hsz⟩ := structOk_spec hst
  have hd : InD f.dom s := by unfold InD; rw [hpc]; exact Fn.pcOf_mem hsz hk
  have hi0 := hck k hk
  unfold Fn.instr at hi0
  rw [hS] at hi0
  cases hf : c.fetch (f.pcOf k) with
  | none => rw [hf] at hi0; cases hi0
  | some d =>
    rw [hf] at hi0
    simp only at hi0
    have hf' : c.fetch s.pc = some d := by rw [hpc]; exact hf
    have hlen := fetch_len hf'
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
      refine Core.Reach.one hd ⟨_, .exec hf' (by rw [hi]; trivial) hx⟩ ?_
      intro s' hst'
      have := step_det hf' hst'
      rw [hx] at this; cases this
      exact .inl (ret_sound hst he h hi0)
    · cases hsu : f.succs k S d with
      | none => rw [hsu] at hi0; cases hi0
      | some outs =>
        rw [hsu] at hi0
        simp only [List.all_eq_true] at hi0
        obtain ⟨hok, s1, hex, p, hp, hpc', ι', h'⟩ := succs_sound hpf hev h hpc hlen hsu
        refine Core.Reach.one hd ⟨s1, .exec hf' hok hex⟩ ?_
        intro s' hst'
        have := step_det hf' hst'
        rw [hex] at this; cases this
        obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound (hi0 p hp)
        obtain ⟨hk', hfw, h''⟩ := edgeOk_sound h' hok'
        refine .inr ⟨(p.1, IExpr.upd ι' θ), ⟨hk', hpc', S'', hS'', h''⟩, ?_⟩
        have := hfw k rfl
        unfold Fn.rk
        simp only
        omega

/-- **Soundness of the RV32 checker**: an accepted function meets its signature, for every
    meaning of tokens, on its own code. -/
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) :
    Meets c [(f.entry, 2 * f.size)] f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hst, -⟩, hentry⟩, hinstr⟩ := h
  intro ⟨ιp, F⟩ s0 he hpre
  have h0 := init_holds hst hpre
  obtain ⟨S0, θ, hS0, hok⟩ := edge_sound hentry
  obtain ⟨hk0, -, h1⟩ := edgeOk_sound h0 hok
  have hat : At f (f.entryVal ιp s0) (0, IExpr.upd (f.entryVal ιp s0) θ) s0 :=
    ⟨hk0, by simp [Fn.pcOf, he.pc], S0, hS0, h1⟩
  have hwf : WellFounded (InvImage (· < ·) f.rk) := InvImage.wf f.rk Nat.lt_wfRel.wf
  exact Core.Reach.wf hwf (fun a s => At f (f.entryVal ιp s0) a s)
    (fun a s hat => point_sound hst hinstr he a s hat) _ s0 hat

end NoCompiler.RV32
