import NoCompiler.RV32.Sound.Main

/-
A closed set of functions (unit U9b): every callee a function calls is itself in the set and has
been accepted, so each function meets its signature on its full region, with no callee assumed.
-/
namespace NoCompiler.RV32

theorem Dom.mem_append {D E : Dom} {x : Word} : (D ++ E).mem x ↔ D.mem x ∨ E.mem x := by
  unfold Dom.mem
  simp only [List.any_append, Bool.or_eq_true]

theorem Dom.mem_flatMap_of {l : List (Word × Typed.Sig × Dom)} {e : Word × Typed.Sig × Dom}
    (he : e ∈ l) {x : Word} (h : Dom.mem e.2.2 x) : Dom.mem (l.flatMap (·.2.2)) x := by
  unfold Dom.mem at h ⊢
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.1 h
  exact List.any_eq_true.2 ⟨r, List.mem_flatMap.2 ⟨e, he, hr⟩, hx⟩

theorem Fn.dom_sub_fullDom (f : Fn) : f.dom.sub f.fullDom :=
  fun _ hx => Dom.mem_append.2 (.inl hx)

/-- **Soundness of a closed set.** If `Prog.ok` accepts a list of functions, each of them meets its
    signature on its full region (its own parcels and its callees'), for every meaning of tokens. -/
theorem Prog.sound (c : Code) (T : TokEnv) :
    ∀ (fs : List Fn), Prog.ok c fs = true → ∀ f ∈ fs, Meets c f.fullDom f.entry T f.sig
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hchk, hcl⟩, hrest⟩ := h
    have ih := Prog.sound c T fs hrest
    rcases List.mem_cons.1 hf with rfl | hf
    · refine f.check_sound_in c T f.dom_sub_fullDom (fun t g' Dg hl => ?_) hchk
      have hm := Typed.lookup_mem hl
      obtain ⟨f', hf', he⟩ := hcl _ hm
      simp only [beq_iff_eq, Bool.and_eq_true] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      refine ⟨?_, fun x hx => ?_⟩
      · have := ih f' hf'
        rw [h1, h2, h3] at this
        exact this
      · exact Dom.mem_append.2 (.inr (Dom.mem_flatMap_of hm hx))
    · exact ih f hf

/-- Every function of an accepted set is accepted on the image (the premise of `Fn.pre_sat_in`). -/
theorem Prog.check_of_mem (c : Code) :
    ∀ (fs : List Fn), Prog.ok c fs = true → ∀ f ∈ fs, f.check c = true
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.ok, Bool.and_eq_true] at h
    obtain ⟨⟨hchk, -⟩, hrest⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hchk
    · exact Prog.check_of_mem c fs hrest f hf

end NoCompiler.RV32
