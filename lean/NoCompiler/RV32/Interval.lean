import NoCompiler.Typed.CheckBase

namespace NoCompiler.RV32.Interval
open Typed

inductive Bound where
  | lower (x : Var) (c : Int)
  | upper (x : Var) (c : Int)
  | multiple (x : Var) (d : Nat)
  deriving Repr

def Bound.Valid (ι : Val) : Bound → Prop
  | .lower x c => c ≤ ι x
  | .upper x c => ι x ≤ c
  | .multiple x d => (d : Int) ∣ ι x

def linearBound (e : IExpr) : List Bound :=
  match e.terms with
  | [(k, x)] =>
    if k == 1 then [.lower x (-e.const)]
    else if k == -1 then [.upper x e.const] else []
  | _ => []

def exactMultiple (e : IExpr) : List Bound :=
  match e.terms with
  | [(k, x)] => if k == 1 || k == -1 then [.multiple x e.const.natAbs] else []
  | _ => []

def joinBound : Bound → Bound → Option Bound
  | .lower x a, .lower y b => if x == y then some (.lower x (min a b)) else none
  | .upper x a, .upper y b => if x == y then some (.upper x (max a b)) else none
  | .multiple x a, .multiple y b => if x == y then some (.multiple x (Nat.gcd a b)) else none
  | _, _ => none

theorem exactMultiple_sound {ι : Val} {e : IExpr} (h : e.eval ι = 0) :
    ∀ b ∈ exactMultiple e, b.Valid ι := by
  rcases e with ⟨c, ts⟩
  intro b hb
  cases ts with
  | nil => simp [exactMultiple] at hb
  | cons t ts =>
    rcases t with ⟨k, x⟩
    cases ts with
    | cons t ts => simp [exactMultiple] at hb
    | nil =>
      simp only [exactMultiple, Bool.or_eq_true, beq_iff_eq] at hb
      split at hb
      · rename_i hk
        simp only [List.mem_singleton] at hb
        subst b
        simp only [Bound.Valid]
        rcases hk with rfl | rfl
        · simp [IExpr.eval] at h
          have hx : ι x = -c := by omega
          rw [hx, Int.dvd_neg]
          exact Int.natAbs_dvd_self
        · simp [IExpr.eval] at h
          have hx : ι x = c := by omega
          rw [hx]
          exact Int.natAbs_dvd_self
      · simp at hb

theorem joinBound_sound {ι : Val} {p q b : Bound} (h : joinBound p q = some b)
    (hv : p.Valid ι ∨ q.Valid ι) : b.Valid ι := by
  cases p <;> cases q <;> simp only [joinBound, beq_iff_eq] at h <;> try contradiction
  all_goals
    split at h
    · rename_i he
      subst_vars
      simp only [Option.some.injEq] at h
      subst b
      simp only [Bound.Valid] at hv ⊢
      first
      | rcases hv with hv | hv <;> omega
      | exact hv.elim (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)))
          (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)))
    · contradiction

private def meetBound : Bound → Bound → Option Bound
  | .lower x a, .lower y b => if x == y then some (.lower x (max a b)) else none
  | .upper x a, .upper y b => if x == y then some (.upper x (min a b)) else none
  | .multiple x a, .multiple y b => if x == y then some (.multiple x (Nat.lcm a b)) else none
  | _, _ => none

private theorem meetBound_sound {ι : Val} {p q b : Bound} (h : meetBound p q = some b)
    (hp : p.Valid ι) (hq : q.Valid ι) : b.Valid ι := by
  cases p <;> cases q <;> simp only [meetBound, beq_iff_eq] at h <;> try contradiction
  all_goals
    split at h
    · subst_vars
      simp only [Option.some.injEq] at h
      subst b
      simp only [Bound.Valid] at hp hq ⊢
      first | omega | exact Int.coe_lcm_dvd hp hq
    · contradiction

private def insertBound (b : Bound) : List Bound → List Bound
  | [] => [b]
  | a :: as => match meetBound b a with
    | some c => c :: as
    | none => a :: insertBound b as

private theorem insertBound_sound {ι : Val} {b : Bound} {bs : List Bound}
    (hb : b.Valid ι) (hs : ∀ a ∈ bs, a.Valid ι) : ∀ a ∈ insertBound b bs, a.Valid ι := by
  induction bs with
  | nil => simpa [insertBound] using hb
  | cons a bs ih =>
    have ha := hs a (List.mem_cons_self ..)
    have ht : ∀ c ∈ bs, c.Valid ι := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    intro c hc
    cases hm : meetBound b a with
    | none =>
      simp only [insertBound, hm, List.mem_cons] at hc
      exact hc.elim (fun e => e ▸ ha) (ih ht c)
    | some d =>
      simp only [insertBound, hm, List.mem_cons] at hc
      exact hc.elim (fun e => e ▸ meetBound_sound hm hb ha) (ht c)

/-- Keep one lower bound, upper bound and divisor per variable before joining disjunctions. -/
def compactBounds : List Bound → List Bound
  | [] => []
  | b :: bs => insertBound b (compactBounds bs)

theorem compactBounds_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι) :
    ∀ b ∈ compactBounds bs, b.Valid ι := by
  induction bs with
  | nil => simp [compactBounds]
  | cons b bs ih =>
    exact insertBound_sound (h b (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

def atomBounds : Constr → List Bound
  | .le a b => linearBound (b.sub a)
  | .eq a b => linearBound (a.sub b) ++ linearBound (b.sub a) ++ exactMultiple (a.sub b)
  | .dvd d ⟨0, [(k, x)]⟩ => if k == 1 then [.multiple x d] else []
  | .and p q => atomBounds p ++ atomBounds q
  | .or p q =>
    let right := compactBounds (atomBounds q)
    (compactBounds (atomBounds p)).flatMap fun a => right.filterMap (joinBound a)
  | _ => []

def boundsOf (facts : List Constr) : List Bound := facts.flatMap atomBounds

theorem linearBound_sound {ι : Val} {e : IExpr} (h : 0 ≤ e.eval ι) :
    ∀ b ∈ linearBound e, b.Valid ι := by
  intro b hb
  rcases e with ⟨c, ts⟩
  cases ts with
  | nil => simp [linearBound] at hb
  | cons t ts =>
    rcases t with ⟨k, x⟩
    cases ts with
    | cons t ts => simp [linearBound] at hb
    | nil =>
      simp only [linearBound] at hb
      split at hb
      · rename_i hk
        simp only [beq_iff_eq] at hk
        subst k
        simp only [List.mem_singleton] at hb
        subst b
        simp [IExpr.eval] at h
        simp [Bound.Valid]
        omega
      · split at hb
        · rename_i hk
          simp only [beq_iff_eq] at hk
          subst k
          simp only [List.mem_singleton] at hb
          subst b
          simp [IExpr.eval] at h
          simp [Bound.Valid]
          omega
        · simp at hb

theorem atomBounds_sound {ι : Val} (p : Constr) (hp : p.holds ι) :
    ∀ b ∈ atomBounds p, b.Valid ι := by
  induction p with
  | le a c =>
    intro b hb
    exact linearBound_sound (by simp [Constr.holds, Constr.eval] at hp; simpa using hp) b hb
  | eq a c =>
    intro b hb
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hp
    simp only [atomBounds, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact linearBound_sound (by simp [hp]) b hb
    · exact linearBound_sound (by simp [hp]) b hb
    · exact exactMultiple_sound (by simp [hp]) b hb
  | dvd d e =>
    intro b hb
    rcases e with ⟨c, ts⟩
    by_cases hc : c = 0
    · subst c
      cases ts with
      | nil => simp [atomBounds] at hb
      | cons t ts =>
        rcases t with ⟨k, x⟩
        cases ts with
        | cons t ts => simp [atomBounds] at hb
        | nil =>
          simp only [atomBounds] at hb
          split at hb
          · rename_i hk
            simp only [beq_iff_eq] at hk
            subst k
            simp only [List.mem_singleton] at hb
            subst b
            simpa [Bound.Valid, Int.dvd_iff_emod_eq_zero, Constr.holds, Constr.eval, IExpr.eval] using hp
          · simp at hb
    · cases c <;> simp_all [atomBounds]
  | and p q ihp ihq =>
    intro b hb
    simp only [Constr.holds, Constr.eval, Bool.and_eq_true] at hp
    simp only [atomBounds, List.mem_append] at hb
    exact hb.elim (fun h => ihp hp.1 b h) (fun h => ihq hp.2 b h)
  | or p q ihp ihq =>
    intro b hb
    simp only [Constr.holds, Constr.eval, Bool.or_eq_true] at hp
    simp only [atomBounds, List.mem_flatMap, List.mem_filterMap] at hb
    obtain ⟨a, ha, c, hc, hj⟩ := hb
    exact joinBound_sound hj (hp.imp (fun h => compactBounds_sound (ihp h) a ha)
      (fun h => compactBounds_sound (ihq h) c hc))
  | tt | ff | not _ => simp [atomBounds]

theorem boundsOf_sound {ι : Val} {facts : List Constr} (h : ∀ p ∈ facts, p.holds ι) :
    ∀ b ∈ boundsOf facts, b.Valid ι := by
  intro b hb
  obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp hb
  exact atomBounds_sound p (h p hp) b hbp

def tighten (lower : Bool) (c : Int) : Option Int → Option Int
  | none => some c
  | some best => some (if lower then max c best else min c best)

def varLimit (x : Var) (lower : Bool) : List Bound → Option Int
  | [] => none
  | b :: bs =>
    match b with
    | .lower y c => if lower && x == y then tighten lower c (varLimit x lower bs)
                    else varLimit x lower bs
    | .upper y c => if !lower && x == y then tighten lower c (varLimit x lower bs)
                    else varLimit x lower bs
    | .multiple .. => varLimit x lower bs

def Limit (lower : Bool) (c v : Int) : Prop := if lower then c ≤ v else v ≤ c

theorem tighten_sound {lower : Bool} {c v bound : Int} {best : Option Int}
    (hc : Limit lower c v) (hb : ∀ n, best = some n → Limit lower n v)
    (ho : tighten lower c best = some bound) : Limit lower bound v := by
  cases best with
  | none => simpa [tighten] using (Option.some.inj ho ▸ hc)
  | some n =>
    have hn := hb n rfl
    cases lower <;> simp [tighten] at ho <;> subst bound
    · exact Int.le_min.mpr ⟨hc, hn⟩
    · exact Int.max_le.mpr ⟨hc, hn⟩

theorem varLimit_sound {ι : Val} {x : Var} {lower : Bool} {bs : List Bound}
    (h : ∀ b ∈ bs, b.Valid ι) {c : Int} (hc : varLimit x lower bs = some c) :
    Limit lower c (ι x) := by
  induction bs generalizing c with
  | nil => cases hc
  | cons b bs ih =>
    have htail : ∀ b ∈ bs, b.Valid ι := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hhead := h b (List.mem_cons_self ..)
    cases b with
    | lower y n =>
      cases lower with
      | false => exact ih htail (by simpa [varLimit] using hc)
      | true =>
        by_cases hxy : x = y
        · subst y
          exact tighten_sound hhead (fun _ hn => ih htail hn) (by simpa [varLimit] using hc)
        · exact ih htail (by simpa [varLimit, hxy] using hc)
    | upper y n =>
      cases lower with
      | true => exact ih htail (by simpa [varLimit] using hc)
      | false =>
        by_cases hxy : x = y
        · subst y
          exact tighten_sound hhead (fun _ hn => ih htail hn) (by simpa [varLimit] using hc)
        · exact ih htail (by simpa [varLimit, hxy] using hc)
    | multiple => exact ih htail hc

def linearLimit (bs : List Bound) (lower : Bool) : List (Var × Int) → Option Int
  | [] => some 0
  | (x, a) :: ts => do
    let v ← varLimit x (if a < 0 then !lower else lower) bs
    let tail ← linearLimit bs lower ts
    pure (a * v + tail)

theorem linearLimit_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι)
    {lower : Bool} {ts : List (Var × Int)} {c : Int} (hc : linearLimit bs lower ts = some c) :
    Limit lower c (Lin.evalT ι ts) := by
  induction ts generalizing c with
  | nil =>
    have hc : c = 0 := (Option.some.inj hc).symm
    subst c
    cases lower <;> simp [Limit, Lin.evalT]
  | cons t ts ih =>
    rcases t with ⟨x, a⟩
    cases hv : varLimit x (if a < 0 then !lower else lower) bs with
    | none => simp [linearLimit, hv] at hc
    | some v =>
      cases ht : linearLimit bs lower ts with
      | none => simp [linearLimit, hv, ht] at hc
      | some tail =>
        simp [linearLimit, hv, ht] at hc
        subst c
        have hl := ih ht
        have hm := varLimit_sound h hv
        cases lower <;> by_cases ha : a < 0 <;> simp [ha, Limit, Lin.evalT] at hm hl ⊢
        · have := Int.mul_le_mul_of_nonpos_left (by omega : a ≤ 0) hm
          omega
        · have := Int.mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ a)
          omega
        · have := Int.mul_le_mul_of_nonpos_left (by omega : a ≤ 0) hm
          omega
        · have := Int.mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ a)
          omega

def evalLimit (bs : List Bound) (lower : Bool) (e : IExpr) : Option Int :=
  let l := e.toLin
  (linearLimit bs lower l.t).map (l.c + ·)

theorem evalLimit_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι)
    {lower : Bool} {e : IExpr} {c : Int} (hc : evalLimit bs lower e = some c) :
    Limit lower c (e.eval ι) := by
  unfold evalLimit at hc
  cases he : linearLimit bs lower e.toLin.t with
  | none => simp [he] at hc
  | some b =>
    simp [he] at hc
    subst c
    have hle := linearLimit_sound h he
    rw [← IExpr.eval_toLin ι e]
    cases lower <;> simp_all [Limit, Lin.eval]

def interval (bs : List Bound) (e : IExpr) : Option (Int × Int) := do
  let lo ← evalLimit bs true e
  let hi ← evalLimit bs false e
  pure (lo, hi)

theorem interval_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι)
    {e : IExpr} {lo hi : Int} (he : interval bs e = some (lo, hi)) :
    lo ≤ e.eval ι ∧ e.eval ι ≤ hi := by
  cases h1 : evalLimit bs true e <;> cases h2 : evalLimit bs false e <;>
    simp [interval, h1, h2] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨evalLimit_sound h h1, evalLimit_sound h h2⟩

def multiple (x : Var) : List Bound → Nat
  | [] => 1
  | .multiple y d :: bs =>
    if x == y then Nat.lcm d (multiple x bs) else multiple x bs
  | _ :: bs => multiple x bs

theorem multiple_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι) (x : Var) :
    (multiple x bs : Int) ∣ ι x := by
  induction bs with
  | nil => simp [multiple]
  | cons b bs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases b with
    | lower | upper => exact ht
    | multiple y d =>
      simp only [multiple, beq_iff_eq]
      split
      · rename_i e
        subst y
        have hd : (d : Int) ∣ ι x := h _ (List.mem_cons_self ..)
        simpa using Int.coe_lcm_dvd hd ht
      · exact ht

def evalMultiple (bs : List Bound) : List (Var × Int) → Nat
  | [] => 0
  | (x, a) :: ts => Int.gcd (a * multiple x bs) (evalMultiple bs ts)

theorem evalMultiple_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι)
    (ts : List (Var × Int)) : (evalMultiple bs ts : Int) ∣ Lin.evalT ι ts := by
  induction ts with
  | nil => simp [evalMultiple, Lin.evalT]
  | cons t ts ih =>
    rcases t with ⟨x, a⟩
    have hm : a * (multiple x bs : Int) ∣ a * ι x := by
      obtain ⟨k, hk⟩ := multiple_sound h x
      exact ⟨k, by rw [hk, Int.mul_assoc]⟩
    exact Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left ..) hm)
      (Int.dvd_trans (Int.gcd_dvd_right ..) ih)

def dvdFast (bs : List Bound) (d : Nat) (e : IExpr) : Bool :=
  let l := e.toLin
  Int.gcd l.c (evalMultiple bs l.t) % d == 0

theorem dvdFast_sound {ι : Val} {bs : List Bound} (h : ∀ b ∈ bs, b.Valid ι)
    {d : Nat} {e : IExpr} (he : dvdFast bs d e = true) : (d : Int) ∣ e.eval ι := by
  have hd : d ∣ Int.gcd e.toLin.c (evalMultiple bs e.toLin.t) :=
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp he)
  have hd' := Int.ofNat_dvd.2 hd
  rw [← IExpr.eval_toLin ι e]
  exact Int.dvd_add (Int.dvd_trans hd' (Int.gcd_dvd_left ..))
    (Int.dvd_trans hd' (Int.dvd_trans (Int.gcd_dvd_right ..) (evalMultiple_sound h _)))

end NoCompiler.RV32.Interval
