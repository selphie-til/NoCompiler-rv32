import NoCompiler.RV32.Sound.Main

/-
A closed set of functions (unit U9b): every callee a function calls is itself in the set and has
been accepted, so each function meets its signature on its full region, with no callee assumed.
With assumed callees (U9c), their contract is a hypothesis. (Units U20b, U20c) A function may have
stops; a callee's are among its caller's, so a callee that may stop is composed as one that
returns or leaves the caller's region at one of the caller's stops (`Prog.soundASStop`). (Unit U23b)
A `partial` function meets its signature without termination (`Prog.soundASP`), and the theorems
that state termination take `isPartial = false`. (Unit U23c) A callee may be `partial` if its caller
is (`Prog.okAS`): a `partial` caller uses only its callees' `MeetsP`. An assumed callee may be
`partial` too; its hypothesis is then `MeetsP` (`Prog.soundALP`, `Prog.soundALStop`, `Prog.soundAL`).
-/
namespace NoCompiler.RV32

theorem Dom.mem_flatMap_of {l : List (Word × Typed.Sig × Dom)} {e : Word × Typed.Sig × Dom}
    (he : e ∈ l) {x : Word} (h : Dom.mem e.2.2 x) : Dom.mem (l.flatMap (·.2.2)) x := by
  unfold Dom.mem at h ⊢
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.1 h
  exact List.any_eq_true.2 ⟨r, List.mem_flatMap.2 ⟨e, he, hr⟩, hx⟩


/-- What `Prog.okAS` gives each function of the list (units U9c, U20b, U20c, U23b, U23c), when every
    assumed callee meets its signature without termination, and or reaches one of its stops when it
    is not `partial`: the function is accepted on the image; every callee of its table is verified
    on a region inside its full region in the same two ways, and each of the callee's stops is one of
    its own and outside its full region; the function meets its signature without termination or
    reaches one of its stops, on its full region; and, if it is not `partial`, it meets it or reaches
    one of its stops. -/
theorem Prog.okAS_all (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, (p.2.1.isPartial = false → MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) ∧
      MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    ∀ (fs : List Fn), Prog.okAS c A fs = true → ∀ f ∈ fs, f.check c = true ∧
      (∀ t g Dg, f.callees.lookup t = some (g, Dg) →
        (∃ Sg, ((g.isPartial = false → MeetsStop c Dg t T g Sg) ∧ MeetsP c Dg t T g Sg) ∧
          ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ f.fullDom.mem x) ∧ Dg.sub f.fullDom) ∧
      (f.sig.isPartial = false → MeetsStop c f.fullDom f.entry T f.sig f.stops) ∧
      MeetsP c f.fullDom f.entry T f.sig f.stops
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.okAS, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨hchk, hap⟩, hcl⟩, hrest⟩ := h
    have ih := Prog.okAS_all c T A hA fs hrest
    rcases List.mem_cons.1 hf with rfl | hf
    · have hap' : ∀ x ∈ f.stops, ¬ f.fullDom.mem x := fun x hx => by
        have := hap x hx; simpa using this
      have hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
          (∃ Sg, ((g.isPartial = false → MeetsStop c Dg t T g Sg) ∧ MeetsP c Dg t T g Sg) ∧
            ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ f.fullDom.mem x) ∧ Dg.sub f.fullDom := by
        intro t g' Dg hl
        have hm := Typed.lookup_mem hl
        have hdom : Dom.sub Dg f.fullDom := fun x hx =>
          Dom.mem_append.2 (.inr (Dom.mem_flatMap_of hm hx))
        refine ⟨?_, hdom⟩
        obtain ⟨-, hcl⟩ := hcl _ hm
        rcases hcl with ⟨f', hf', ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ | ⟨a, ha, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        · obtain ⟨-, -, hs', hp'⟩ := ih f' hf'
          rw [h1, h2, h3] at hs' hp'
          exact ⟨f'.stops, ⟨hs', hp'⟩, fun x hx => ⟨h4 x hx, hap' x (h4 x hx)⟩⟩
        · obtain ⟨hs', hp'⟩ := hA a ha
          rw [h1, h2, h3] at hs' hp'
          exact ⟨a.2.2.2, ⟨hs', hp'⟩, fun x hx => ⟨h4 x hx, hap' x (h4 x hx)⟩⟩
      refine ⟨hchk, hcalls, fun hp => f.check_sound_stop_in c T f.dom_sub_fullDom
        (fun _ _ hfull hd => hfull hd) (fun t g' Dg hl => ?_) hchk hp,
        f.check_soundP_in c T f.dom_sub_fullDom (fun _ _ hfull hd => hfull hd)
          (fun t g' Dg hl => let ⟨⟨Sg, hm, hSg⟩, hsub⟩ := hcalls t g' Dg hl
            ⟨⟨Sg, hm.2, hSg⟩, hsub⟩) hchk⟩
      -- a callee of a function that is not `partial` is not `partial` (`Prog.okAS`)
      obtain ⟨⟨Sg, hm, hSg⟩, hsub⟩ := hcalls t g' Dg hl
      have hnp := (hcl _ (Typed.lookup_mem hl)).1
      rw [hp] at hnp
      exact ⟨⟨Sg, hm.1 (by simpa using hnp), hSg⟩, hsub⟩
    · exact ih f hf

/-- Assumed callees that meet their signatures or reach one of their stops do so without
    termination too. -/
theorem Prog.hA_stop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    ∀ p ∈ A, (p.2.1.isPartial = false → MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) ∧
      MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2 := fun p hp => ⟨fun _ => hA p hp, (hA p hp).toP⟩

/-- (unit U23c) The hypothesis on assumed callees that may be `partial`: `MeetsP` for a `partial`
    one, `MeetsStop` for the others. -/
theorem Prog.hA_loop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, if p.2.1.isPartial then MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) :
    ∀ p ∈ A, (p.2.1.isPartial = false → MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) ∧
      MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2 := fun p hp => by
  have h := hA p hp
  cases hq : p.2.1.isPartial
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun _ => h, h.toP⟩
  · simp only [hq, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' (by decide), h⟩

/-- **Soundness of a set with assumed callees that may stop** (units U9c, U20b, U20c). If
    `Prog.okAS` accepts a list of functions, then, provided every assumed callee meets its
    signature or reaches one of its stops, on its own region (the hypothesis `hA`, about the
    callee's actual bytes in `c`; the checker does not decide it), each function of the list that
    is not `partial` (unit U23b) meets its signature or reaches one of its stops, on its full
    region, for every meaning of tokens. A callee's stops are among its caller's, and the caller's
    are apart from its full region (`Prog.okAS`), so a callee that reaches a stop leaves the
    caller's region at one of the caller's stops. -/
theorem Prog.soundASStop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c f.fullDom f.entry T f.sig f.stops :=
  (Prog.okAS_all c T A (Prog.hA_stop c T A hA) fs h f hf).2.2.1 hp

/-- **Soundness of a set with assumed callees, without termination** (unit U23b): as
    `Prog.soundASStop`, each function of the list, `partial` or not, meets its signature without
    termination or reaches one of its stops (`MeetsP`), on its full region. -/
theorem Prog.soundASP (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) :
    MeetsP c f.fullDom f.entry T f.sig f.stops :=
  (Prog.okAS_all c T A (Prog.hA_stop c T A hA) fs h f hf).2.2.2

/-- **Soundness of a set with assumed callees that may be `partial`, without termination** (unit
    U23c): as `Prog.soundASP`, provided every assumed callee meets its signature without termination
    or reaches one of its stops if it is `partial`, and meets it or reaches one of its stops if it is
    not (the hypothesis `hA`, about the callee's actual bytes in `c`; the checker does not decide it),
    each function of the list meets its signature without termination or reaches one of its stops. -/
theorem Prog.soundALP (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, if p.2.1.isPartial then MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) :
    MeetsP c f.fullDom f.entry T f.sig f.stops :=
  (Prog.okAS_all c T A (Prog.hA_loop c T A hA) fs h f hf).2.2.2

/-- (unit U23c) As `Prog.soundALP`, a function of the list that is not `partial` meets its signature
    or reaches one of its stops: `Prog.okAS` gives it no `partial` callee. -/
theorem Prog.soundALStop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, if p.2.1.isPartial then MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c f.fullDom f.entry T f.sig f.stops :=
  (Prog.okAS_all c T A (Prog.hA_loop c T A hA) fs h f hf).2.2.1 hp

/-- (unit U23c) As `Prog.soundALStop`, a function of the list that has no stops meets its
    signature. -/
theorem Prog.soundAL (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, if p.2.1.isPartial then MeetsP c p.2.2.1 p.1 T p.2.1 p.2.2.2
      else MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) (hns : f.stops = [] := by rfl)
    (hp : f.sig.isPartial = false := by rfl) : Meets c f.fullDom f.entry T f.sig := by
  have hm := Prog.soundALStop c T A hA fs h f hf hp
  rw [hns] at hm
  exact MeetsStop.nil_iff.mp hm

/-- **Soundness of a set with assumed callees that may stop, for a function without stops** (unit
    U20c): as `Prog.soundASStop`, a function of the list that has no stops meets its signature. -/
theorem Prog.soundAS (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom × List Word))
    (hA : ∀ p ∈ A, MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2) (fs : List Fn)
    (h : Prog.okAS c A fs = true) (f : Fn) (hf : f ∈ fs) (hns : f.stops = [] := by rfl)
    (hp : f.sig.isPartial = false := by rfl) : Meets c f.fullDom f.entry T f.sig := by
  have hm := Prog.soundASStop c T A hA fs h f hf hp
  rw [hns] at hm
  exact MeetsStop.nil_iff.mp hm

/-- Assumed callees that meet their signatures meet them or reach one of no stops. -/
theorem Prog.hA_nil (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) :
    ∀ p ∈ A.map (fun a => (a.1, a.2.1, a.2.2, ([] : List Word))),
      MeetsStop c p.2.2.1 p.1 T p.2.1 p.2.2.2 := fun p hp => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact MeetsStop.nil_iff.mpr (hA a ha)

/-- **Soundness of a set with assumed callees, with stops** (units U9c and U20b). If `Prog.okA`
    accepts a list of functions, then, provided every assumed callee meets its signature on its own
    region (the hypothesis `hA`, about the callee's actual bytes in `c`; the checker does not
    decide it), each function of the list meets its signature or reaches one of its stops, on its
    full region, for every meaning of tokens. -/
theorem Prog.soundAStop (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) (fs : List Fn) (h : Prog.okA c A fs = true)
    (f : Fn) (hf : f ∈ fs) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c f.fullDom f.entry T f.sig f.stops :=
  Prog.soundASStop c T _ (Prog.hA_nil c T A hA) fs h f hf hp

/-- (unit U23b) As `Prog.soundAStop`, without termination: each function of the list, `partial` or
    not, meets its signature without termination or reaches one of its stops. -/
theorem Prog.soundAP (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) (fs : List Fn) (h : Prog.okA c A fs = true)
    (f : Fn) (hf : f ∈ fs) : MeetsP c f.fullDom f.entry T f.sig f.stops :=
  Prog.soundASP c T _ (Prog.hA_nil c T A hA) fs h f hf

/-- **Soundness of a set with assumed callees** (unit U9c). If `Prog.okA` accepts a list of
    functions, then, provided every assumed callee meets its signature on its own region (the
    hypothesis `hA`, about the callee's actual bytes in `c`; the checker does not decide it), each
    function of the list that has no stops meets its signature on its full region, for every
    meaning of tokens. -/
theorem Prog.soundA (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) (fs : List Fn) (h : Prog.okA c A fs = true)
    (f : Fn) (hf : f ∈ fs) (hns : f.stops = [] := by rfl)
    (hp : f.sig.isPartial = false := by rfl) : Meets c f.fullDom f.entry T f.sig := by
  have hm := Prog.soundAStop c T A hA fs h f hf hp
  rw [hns] at hm
  exact MeetsStop.nil_iff.mp hm

/-- `Prog.ok` is `Prog.okA` with nothing assumed. -/
theorem Prog.ok_eq_okA (c : Code) (fs : List Fn) : Prog.ok c fs = Prog.okA c [] fs := rfl

/-- **Soundness of a closed set, with stops** (unit U20b). If `Prog.ok` accepts a list of functions,
    each of them meets its signature or reaches one of its stops, on its full region (its own
    parcels and its callees'), for every meaning of tokens. -/
theorem Prog.soundStop (c : Code) (T : TokEnv) (fs : List Fn) (h : Prog.ok c fs = true)
    (f : Fn) (hf : f ∈ fs) (hp : f.sig.isPartial = false := by rfl) :
    MeetsStop c f.fullDom f.entry T f.sig f.stops :=
  Prog.soundAStop c T [] (fun _ hp => absurd hp List.not_mem_nil) fs ((Prog.ok_eq_okA c fs) ▸ h)
    f hf hp

/-- **Soundness of a closed set, without termination** (unit U23b). If `Prog.ok` accepts a list of
    functions, each of them, `partial` or not, meets its signature without termination or reaches
    one of its stops (`MeetsP`), on its full region, for every meaning of tokens. -/
theorem Prog.soundP (c : Code) (T : TokEnv) (fs : List Fn) (h : Prog.ok c fs = true) (f : Fn)
    (hf : f ∈ fs) : MeetsP c f.fullDom f.entry T f.sig f.stops :=
  Prog.soundAP c T [] (fun _ hp => absurd hp List.not_mem_nil) fs ((Prog.ok_eq_okA c fs) ▸ h) f hf

/-- **Soundness of a closed set.** If `Prog.ok` accepts a list of functions, each of them that has no
    stops meets its signature on its full region (its own parcels and its callees'), for every
    meaning of tokens. -/
theorem Prog.sound (c : Code) (T : TokEnv) (fs : List Fn) (h : Prog.ok c fs = true) (f : Fn)
    (hf : f ∈ fs) (hns : f.stops = [] := by rfl) (hp : f.sig.isPartial = false := by rfl) :
    Meets c f.fullDom f.entry T f.sig :=
  Prog.soundA c T [] (fun _ hp => absurd hp List.not_mem_nil) fs ((Prog.ok_eq_okA c fs) ▸ h) f hf hns
    hp

/-- Every function of an accepted set with assumed callees that may stop is accepted on the image. -/
theorem Prog.checkAS_of_mem (c : Code) (A : List (Word × Typed.Sig × Dom × List Word)) :
    ∀ (fs : List Fn), Prog.okAS c A fs = true → ∀ f ∈ fs, f.check c = true
  | [], _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, h, f, hf => by
    simp only [Prog.okAS, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hchk, -⟩, -⟩, hrest⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hchk
    · exact Prog.checkAS_of_mem c A fs hrest f hf

/-- Every function of an accepted set is accepted on the image (the premise of `Fn.pre_sat_in`). -/
theorem Prog.check_of_mem (c : Code) (fs : List Fn) (h : Prog.ok c fs = true) :
    ∀ f ∈ fs, f.check c = true :=
  Prog.checkAS_of_mem c [] fs h

/-- Every function of an accepted set with assumed callees is accepted on the image. -/
theorem Prog.checkA_of_mem (c : Code) (A : List (Word × Typed.Sig × Dom)) (fs : List Fn)
    (h : Prog.okA c A fs = true) : ∀ f ∈ fs, f.check c = true :=
  Prog.checkAS_of_mem c _ fs h

end NoCompiler.RV32
