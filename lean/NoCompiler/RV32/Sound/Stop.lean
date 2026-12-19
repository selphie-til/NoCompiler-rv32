import NoCompiler.RV32.Sound.Tail

/-
Stops (unit U20b, docs/rv32/u20-noreturn-design.md): what `Fn.stopOk` gives the proof. The call or
jump goes to a known address `t` of `Fn.stops` that is outside the function's full region and so,
when the region `D` lies inside the full region, outside `D`: the run leaves `D` at the entry of the
stop, which `Spec.DoneOrStop` allows. The instruction changes ra (a call) or nothing but the pc (a
jump), so sp stays where it is and the step is allowed (`Perm.spOk`).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

theorem Dom.mem_append {D E : Dom} {x : Word} : (D ++ E).mem x ↔ D.mem x ∨ E.mem x := by
  unfold Dom.mem
  simp only [List.any_append, Bool.or_eq_true]

theorem Fn.dom_sub_fullDom (f : Fn) : f.dom.sub f.fullDom :=
  fun _ hx => Dom.mem_append.2 (.inl hx)

/-- The instructions `stopOk` accepts: a call (`jal ra`, `jalr ra`) or a jump without link. -/
theorem stop_shape {f : Fn} {k : Nat} {S : Ty} {i : Instr} (h : f.stopOk k S i = true) :
    i.effect = Effect.call ∨ ((∃ off, i = .jal 0 off) ∨ ∃ rs1 off, i = .jalr 0 rs1 off) := by
  unfold Fn.stopOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
  cases i with
  | jal rd off =>
    simp only [decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact .inr (.inl ⟨off, rfl⟩)
    · exact .inl rfl
  | jalr rd rs1 off =>
    simp only [decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact .inr (.inr ⟨rs1, off, rfl⟩)
    · exact .inl rfl
  | _ => cases h

/-- What `stopOk` checks of the target. -/
theorem stop_spec {f : Fn} {k : Nat} {S : Ty} {i : Instr} (h : f.stopOk k S i = true) :
    ∃ t, f.callTarget k S i = some t ∧ t ∈ f.stops ∧ t.toNat % 2 = 0 ∧ ¬ f.fullDom.mem t := by
  unfold Fn.stopOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hT : f.callTarget k S i with
  | none => rw [hT] at h; cases h
  | some t =>
    rw [hT] at h
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact ⟨t, rfl, h.1.1, h.1.2, h.2⟩

/-- **A stop.** From a state the point's type describes, the call or jump that `stopOk` accepts goes
    to a stop outside `D` (`hstopD`): the run leaves the region there, as `DoneOrStop` allows. -/
theorem stop_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp} {S : Ty}
    {s s0 : State} {ι : Val} {k : Nat} {d : Decoded}
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat) (hspv : ∃ x, f.spVar = some x)
    (h : Holds f (f.entryVal ιp s0) S s ι) (hpc : s.pc = f.pcOf k) (hf : c.fetch s.pc = some d)
    (hd : InD D s) (hstopD : ∀ t ∈ f.stops, ¬ f.fullDom.mem t → ¬ D.mem t)
    (hso : f.stopOk k S d.instr = true) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D
      (fun s2 => ¬ InD D s2 ∧ (Sig.spec f.sig T).DoneOrStop f.stops (ιp, F) s0 s2) s := by
  obtain ⟨t, hT, hmem, ht, hfull⟩ := stop_spec hso
  have hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat := hpre.2.2.2.2.2.1
  -- the instruction's result: the pc at the stop, sp as it was
  obtain ⟨s1, hex, hsp1, hpc1⟩ : ∃ s1, exec d.instr d.len s = some s1 ∧
      s1.reg Reg.sp = s.reg Reg.sp ∧ s1.pc = t := by
    rcases stop_shape hso with hc | hj
    · exact ⟨_, call_exec h hpc hc hT ht,
        by rw [State.reg_setPc]; exact State.reg_setReg_ne s (by decide) _, rfl⟩
    · exact ⟨_, tail_exec h hpc hj hT ht, rfl, rfl⟩
  have hin1 : InstrOk ((Sig.spec f.sig T).perm (ιp, F) s0) d.instr s := by
    rcases stop_shape hso with hc | ⟨off, hi⟩ | ⟨rs1, off, hi⟩
    · rcases effect_call hc with ⟨off, hi⟩ | ⟨rs1, off, hi⟩ <;> rw [hi] <;> trivial
    · rw [hi]; trivial
    · rw [hi]; trivial
  have hspok : ((Sig.spec f.sig T).perm (ιp, F) s0).spOk (s1.reg Reg.sp) :=
    spOk_same rfl hstkle h hsp hspv hsp1
  refine Core.Reach.one hd ⟨s1, .exec hf hin1 hex hspok (Perm.Havoc.refl _ _ _)⟩ (fun s' hst' => ?_)
  obtain ⟨s1', hx1, -, hh⟩ := Step.inv hf hst'
  rw [hex] at hx1; cases hx1
  have hpc' : s'.pc = t := hh.pc.trans hpc1
  exact ⟨by unfold InD; rw [hpc']; exact hstopD t hmem hfull, .inr (by rw [hpc']; exact hmem)⟩

end NoCompiler.RV32
