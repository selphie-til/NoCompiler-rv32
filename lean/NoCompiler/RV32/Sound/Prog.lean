import NoCompiler.RV32.Sound.Main

/-
A closed set of functions (unit U9b): every callee a function calls is itself in the set and has
been accepted, so each function meets its signature on its full region, with no callee assumed.
-/
namespace NoCompiler.RV32

theorem Dom.mem_flatMap_of {l : List (Word × Typed.Sig × Dom)} {e : Word × Typed.Sig × Dom}
    (he : e ∈ l) {x : Word} (h : Dom.mem e.2.2 x) : Dom.mem (l.flatMap (·.2.2)) x := by
  unfold Dom.mem at h ⊢
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.1 h
  exact List.any_eq_true.2 ⟨r, List.mem_flatMap.2 ⟨e, he, hr⟩, hx⟩


/-- **Soundness of a set with assumed callees, with stops** (units U9c and U20b). If `Prog.okA`
    accepts a list of functions, then, provided every assumed callee meets its signature on its own
    region (the hypothesis `hA`, about the callee's actual bytes in `c`; the checker does not
    decide it), each function of the list meets its signature or reaches one of its stops, on its
    full region, for every meaning of tokens. A callee of the list has no stops (`Prog.okA`), so its
    result is `Meets` (`MeetsStop.nil_iff`). -/
theorem Prog.soundAStop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) :
    ∀ (fs : List Fn), Prog.okA c A fs = true →
      ∀ f ∈ fs, MeetsStop c f.fullDom f.entry T f.sig f.stops
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.okA, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hchk, hcl⟩, hrest⟩ := h
    have ih := Prog.soundAStop c T A hA fs hrest
    rcases List.mem_cons.1 hf with rfl | hf
    · refine f.check_sound_stop_in c T f.dom_sub_fullDom (fun _ _ hfull hd => hfull hd)
        (fun t g' Dg hl => ?_) hchk
      have hm := Typed.lookup_mem hl
      have hdom : Dom.sub Dg f.fullDom := fun x hx => Dom.mem_append.2 (.inr (Dom.mem_flatMap_of hm hx))
      refine ⟨?_, hdom⟩
      rcases hcl _ hm with ⟨f', hf', he⟩ | ⟨a, ha, he⟩
      · simp only [beq_iff_eq] at he
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
        have := ih f' hf'
        rw [h1, h2, h3, List.isEmpty_iff.1 h4] at this
        exact MeetsStop.nil_iff.mp this
      · simp only [beq_iff_eq] at he
        obtain ⟨⟨h1, h2⟩, h3⟩ := he
        have := hA a ha
        rw [h1, h2, h3] at this
        exact this
    · exact ih f hf

/-- **Soundness of a set with assumed callees** (unit U9c). If `Prog.okA` accepts a list of
    functions, then, provided every assumed callee meets its signature on its own region (the
    hypothesis `hA`, about the callee's actual bytes in `c`; the checker does not decide it), each
    function of the list that has no stops meets its signature on its full region, for every
    meaning of tokens. -/
theorem Prog.soundA (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) (fs : List Fn) (h : Prog.okA c A fs = true)
    (f : Fn) (hf : f ∈ fs) (hns : f.stops = [] := by rfl) : Meets c f.fullDom f.entry T f.sig := by
  have hm := Prog.soundAStop c T A hA fs h f hf
  rw [hns] at hm
  exact MeetsStop.nil_iff.mp hm

/-- `Prog.ok` is `Prog.okA` with nothing assumed. -/
theorem Prog.ok_eq_okA (c : Code) :
    ∀ fs : List Fn, Prog.ok c fs = Prog.okA c [] fs
  | [] => rfl
  | f :: fs => by simp [Prog.ok, Prog.okA, Prog.ok_eq_okA c fs]

/-- **Soundness of a closed set, with stops** (unit U20b). If `Prog.ok` accepts a list of functions,
    each of them meets its signature or reaches one of its stops, on its full region (its own
    parcels and its callees'), for every meaning of tokens. -/
theorem Prog.soundStop (c : Code) (T : TokEnv) (fs : List Fn) (h : Prog.ok c fs = true) :
    ∀ f ∈ fs, MeetsStop c f.fullDom f.entry T f.sig f.stops :=
  Prog.soundAStop c T [] (fun _ hp => absurd hp List.not_mem_nil) fs ((Prog.ok_eq_okA c fs) ▸ h)

/-- **Soundness of a closed set.** If `Prog.ok` accepts a list of functions, each of them that has no
    stops meets its signature on its full region (its own parcels and its callees'), for every
    meaning of tokens. -/
theorem Prog.sound (c : Code) (T : TokEnv) (fs : List Fn) (h : Prog.ok c fs = true) (f : Fn)
    (hf : f ∈ fs) (hns : f.stops = [] := by rfl) : Meets c f.fullDom f.entry T f.sig :=
  Prog.soundA c T [] (fun _ hp => absurd hp List.not_mem_nil) fs ((Prog.ok_eq_okA c fs) ▸ h) f hf hns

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

/-- Every function of an accepted set with assumed callees is accepted on the image. -/
theorem Prog.checkA_of_mem (c : Code) (A : List (Word × Typed.Sig × Dom)) :
    ∀ (fs : List Fn), Prog.okA c A fs = true → ∀ f ∈ fs, f.check c = true
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.okA, Bool.and_eq_true] at h
    obtain ⟨⟨hchk, -⟩, hrest⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hchk
    · exact Prog.checkA_of_mem c A fs hrest f hf

end NoCompiler.RV32
