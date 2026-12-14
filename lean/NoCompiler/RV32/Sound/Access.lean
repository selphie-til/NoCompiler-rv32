import NoCompiler.RV32.Sound.Basic

namespace NoCompiler.RV32
open Typed Interval

theorem Holds.bounds_valid {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι) :
    ∀ b ∈ f.bounds S, b.Valid ι :=
  boundsOf_sound fun p hp => (List.mem_append.mp hp).elim (h.facts p) (h.glob p)

theorem affineLe_sound {bs : List Bound} {ι : Val} (hs : ∀ b ∈ bs, b.Valid ι)
    {a b : IExpr} (h : Fn.affineLe bs a b = true) : (.le a b : Constr).holds ι := by
  unfold Fn.affineLe at h
  split at h
  · rename_i c hc
    have hb := evalLimit_sound hs hc
    simp only [Limit, ↓reduceIte, IExpr.eval_sub] at hb
    simp only [decide_eq_true_eq] at h
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq]
    omega
  · contradiction

theorem apartFast_sound {bs : List Bound} {ι : Val} (hs : ∀ b ∈ bs, b.Valid ι)
    {a la b lb : IExpr} (h : Fn.apartFast bs a la b lb = true) :
    (Fn.apart a la b lb).holds ι := by
  simp only [Fn.apartFast, Bool.or_eq_true] at h
  simp only [Fn.apart, Constr.holds, Constr.eval, Bool.or_eq_true]
  exact h.imp (affineLe_sound hs) (affineLe_sound hs)

def BorrowAccess (f : Fn) (ι : Val) (e : IExpr) (w : Nat) (store : Bool) (drop : Bool := false) : Prop :=
  (∃ b ∈ f.sig.borrow, ∃ x, b.cap.kind = .bytes x ∧
    (store = true → x.mode = .rw) ∧ (.le x.base e : Constr).holds ι ∧
    (.le (e.add (.lit w)) (x.base.add x.len) : Constr).holds ι ∧
    (store = true → drop = false → ∀ fl ∈ x.fields, (Fn.apart e (.lit w) (Fn.fieldAt x fl) (.lit 4)).holds ι)) ∧
  (w = 1 ∨ (.dvd w e : Constr).holds ι)

theorem borrowFast_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} {store drop : Bool} (hc : f.borrowFast (f.bounds S) e w store drop = true) :
    BorrowAccess f ι e w store drop := by
  simp only [Fn.borrowFast, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨b, hb, hv⟩, hr⟩ := hc
  cases hx : b.cap.kind with
  | token => simp [hx] at hv
  | bytes x =>
    simp only [hx, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
    obtain ⟨⟨⟨hm, hlo⟩, hhi⟩, hf⟩ := hv
    refine ⟨⟨b, hb, x, hx, ?_, affineLe_sound h.bounds_valid hlo,
      affineLe_sound h.bounds_valid hhi, ?_⟩, ?_⟩
    · intro ht
      exact hm.resolve_left (by simp [ht])
    · intro ht hd fl hfl
      exact apartFast_sound h.bounds_valid (List.all_eq_true.mp (hf.resolve_left (by simp [ht, hd])) fl hfl)
    · exact hr.imp id (fun hd => by
        simpa [Constr.holds, Constr.eval, Int.dvd_iff_emod_eq_zero] using dvdFast_sound h.bounds_valid hd)

theorem loadOk_spec {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} {drop : Bool} (hc : f.loadOk S e w = true) :
    BorrowAccess f ι e w false drop := by
  simp only [Fn.loadOk, Bool.and_eq_true,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨b, hb, hl⟩, ha⟩ := hc
  cases hx : b.cap.kind with
  | token => simp [hx] at hl
  | bytes x =>
    rw [hx, Bool.and_eq_true] at hl
    exact ⟨⟨b, hb, x, hx, by simp, h.ent hl.1, h.ent hl.2, by simp⟩, ha.imp id h.ent⟩

theorem storeOk_spec {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} {drop : Bool} (hc : f.storeOk S e w drop = true) :
    BorrowAccess f ι e w true drop := by
  simp only [Fn.storeOk, Bool.and_eq_true,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨b, hb, hl⟩, ha⟩ := hc
  cases hx : b.cap.kind with
  | token => simp [hx] at hl
  | bytes x =>
    simp only [hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨⟨hm, h1⟩, h2⟩, hf⟩ := hl
    exact ⟨⟨b, hb, x, hx, fun _ => hm, h.ent h1, h.ent h2,
      fun _ hd fl hfl => h.ent (List.all_eq_true.mp (hf.resolve_left (by simp [hd])) fl hfl)⟩, ha.imp id h.ent⟩

def IoAccess (ι : Val) (e : IExpr) (w : Nat) (store : Bool) : Prop :=
  w = 4 ∧ (.le (.lit 0x60000000) e : Constr).holds ι ∧
  (.le (e.add (.lit 4)) (.lit 0x600D0000) : Constr).holds ι ∧
  (.dvd 4 e : Constr).holds ι ∧
  (store = true → ∀ r ∈ ioDeny,
    (.or (.le (e.add (.lit 4)) (.lit r.base.toNat)) (.le (.lit (r.base.toNat + r.size)) e) : Constr).holds ι)

theorem ioFast_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} {store : Bool} (hc : Fn.ioFast (f.bounds S) e w store = true) :
    IoAccess ι e w store := by
  simp only [Fn.ioFast, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hw, hc⟩ := hc
  cases hi : interval (f.bounds S) e with
  | none => simp [hi] at hc
  | some p =>
    rcases p with ⟨lo, hi'⟩
    simp only [hi, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hl, hu⟩, hd⟩, hf⟩ := hc
    have ⟨hlo, hhi⟩ := interval_sound h.bounds_valid hi
    refine ⟨hw, ?_, ?_, ?_, ?_⟩
    · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit]; omega
    · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add]; omega
    · simpa [Constr.holds, Constr.eval, Int.dvd_iff_emod_eq_zero] using dvdFast_sound h.bounds_valid hd
    · intro ht r hr
      have hgap := List.all_eq_true.mp (hf.resolve_left (by simp [ht])) r hr
      simp only [Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq, IExpr.eval_add,
        IExpr.eval_lit] at hgap ⊢
      rcases hgap with hgap | hgap
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

theorem ioLoadOk_spec {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} (hc : f.ioLoadOk S e w = true) :
    IoAccess ι e w false := by
  simp only [Fn.ioLoadOk, Bool.and_eq_true,
    beq_iff_eq] at hc
  exact ⟨hc.1.1.1, h.ent hc.1.1.2, h.ent hc.1.2, h.ent hc.2, by simp⟩

theorem ioStoreOk_spec {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} (h : Holds f ι0 S s ι)
    {e : IExpr} {w : Nat} (hc : f.ioStoreOk S e w = true) :
    IoAccess ι e w true := by
  obtain ⟨hl, hd⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hw, h1, h2, h3, _⟩ := ioLoadOk_spec h hl
  exact ⟨hw, h1, h2, h3, fun _ r hr => h.ent (List.all_eq_true.mp hd r hr)⟩

end NoCompiler.RV32
