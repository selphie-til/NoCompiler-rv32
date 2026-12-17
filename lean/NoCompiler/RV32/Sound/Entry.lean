import NoCompiler.RV32.Sound.Basic

/-
The entry: what the checker's structural conditions give, the valuation that gives the kept
registers' variables their entry values, and the entry type's invariant.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

theorem vars_add (a b : IExpr) : (a.add b).vars = a.vars ++ b.vars := by
  simp [IExpr.vars, IExpr.add, List.map_append]

theorem vars_lit (c : Int) : (IExpr.lit c).vars = [] := rfl

/-! ### The structural conditions, unpacked -/

/-- What `Fn.borrowOk` says of a borrow: an unguarded byte range (read-only or read-write) over
    parameters, not on the heap, with no exit fields or the entry ones, and (unit U18a) word fields
    over parameters. -/
theorem borrowOk_spec {σ : Typed.Sig} {b : Typed.Borrow} (h : Fn.borrowOk σ b = true) :
    b.cap.guard = .tt ∧ ∃ x, b.cap.kind = .bytes x ∧ x.heap = false ∧
      (b.outFields = [] ∨ b.outFields = x.fields) ∧
      (∀ fl ∈ x.fields, fl.byte = false ∧ ∀ y ∈ fl.ty.vars, y ∈ σ.params) ∧
      (∀ y ∈ x.base.vars, y ∈ σ.params) ∧ (∀ y ∈ x.len.vars, y ∈ σ.params) := by
  unfold Fn.borrowOk at h
  cases hk : b.cap.kind with
  | token t => simp [hk] at h
  | bytes x =>
    simp only [hk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
      List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, and_assoc] at h
    obtain ⟨hg, hh, ho, -, hf, hb, hl⟩ := h
    exact ⟨hg, x, rfl, hh, ho, hf, hb, hl⟩

theorem sigOk_spec {f : Fn} (h : f.sigOk = true) :
    (∀ b ∈ f.sig.borrow, Fn.borrowOk f.sig b = true) ∧ f.sig.take = [] ∧ f.sig.give = [] ∧
    (∀ p ∈ f.sig.inRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params) ∧
    (∀ y ∈ f.sig.pre.vars, y ∈ f.sig.params) ∧
    (∀ p ∈ f.sig.outRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.post.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.outVars, y ∉ f.sig.params) := by
  unfold Fn.sigOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hb, ht, hg, hi, hpre, ho, hpost, -, hov⟩ := h
  exact ⟨hb, ht, hg, hi, hpre, ho, hpost, fun y hy => by simpa using hov y hy⟩

theorem structOk_spec {f : Fn} (h : f.structOk = true) :
    f.sigOk = true ∧ f.regVar.map (·.1) = keptRegs ∧ f.protectedVars.Nodup ∧
    (∀ x ∈ f.protectedVars, x < f.fresh) ∧ (∀ y ∈ f.sig.outVars, y ∉ f.protectedVars) ∧
    (∀ L ∈ f.loops, L.head ≤ L.last ∧ L.last < f.size ∧ ∀ x ∈ L.meas.vars, x < f.fresh) ∧
    f.loops.Pairwise (fun K L => K.head < L.head ∧ (K.last < L.head ∨ L.last ≤ K.last)) ∧
    f.entry.toNat % 2 = 0 ∧ (f.linkedFill = true ∨ 2 * f.size < 2 ^ 32) := by
  rw [Fn.structOk, Bool.and_eq_true] at h
  have h := h.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', and_assoc] at h
  obtain ⟨hs, hr, hn, hp, ho, hl, hpw, he, hsz, -⟩ := h
  exact ⟨hs, hr, hn, hp, fun y hy => by simpa using ho y hy, fun L hL => ⟨(hl L hL).1, (hl L hL).2.1,
    fun x hx => by simpa using (hl L hL).2.2 x hx⟩, hpw, he, hsz⟩

theorem Fn.pcOf_mem {f : Fn} (hst : f.structOk = true) {k : Nat} (hk : k < f.size)
    {S : Ty} (hS : f.tyAt k = some S) : f.dom.mem (f.pcOf k) := by
  cases hr : f.romFrame || f.linkedFill
  · obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := structOk_spec hst
    simp only [Bool.or_eq_false_iff] at hr
    exact pcOf_mem_of_not_romFrame hr.1 hr.2 (hsz.resolve_left (by simp [hr.2])) hk
  · rw [Fn.structOk, Bool.and_eq_true] at hst
    have hpoints := hst.2
    simp only [hr, Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at hpoints
    have hp : (k, S) ∈ f.types := Typed.lookup_mem hS
    exact hpoints (k, S) hp

theorem param_protected {f : Fn} {x : Var} (h : x ∈ f.sig.params) : x ∈ f.protectedVars :=
  List.mem_append_left _ h

/-- (unit U15c) A fact of `keptInFacts`: for an `in` clause `q` of a kept register whose entry value's
    variable is `x`, `x ≡ q.2 (mod 2^32)` or a bound of the word `x`. -/
theorem keptInFacts_spec {f : Fn} {p : Constr} (hp : p ∈ f.keptInFacts) :
    ∃ q ∈ f.sig.inRegs, ∃ x, f.regVar.lookup q.1 = some x ∧
      p ∈ eqMod32 (.var x) q.2 :: wordFacts x := by
  unfold Fn.keptInFacts at hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  cases hx : f.regVar.lookup q.1 with
  | none => simp [hx] at hp
  | some x => simp only [hx] at hp; exact ⟨q, hq, x, hx, hp⟩

/-- The global facts mention parameters and the entry values of the kept registers only. -/
theorem globFacts_vars {f : Fn} (hs : f.sigOk = true) :
    ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars := by
  obtain ⟨hb, -, -, hi, hpv, -⟩ := sigOk_spec hs
  intro p hp y hy
  simp only [Fn.globFacts, List.mem_cons, List.mem_append, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨b, hbm, hp⟩ | hp
  · exact param_protected (hpv y hy)
  rotate_left
  · obtain ⟨q, hq, x, hx, hp⟩ := keptInFacts_spec hp
    have hxp : x ∈ f.protectedVars :=
      List.mem_append_right _ (List.mem_map.2 ⟨_, Typed.lookup_mem hx, rfl⟩)
    simp only [wordFacts, eqMod32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [Typed.Constr.vars, IExpr.vars, IExpr.sub, IExpr.add, IExpr.smul, IExpr.var,
        List.map_append, List.map_cons, List.map_nil, List.map_map, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | hy
      · exact hxp
      · apply param_protected
        apply hi q hq y
        simpa [IExpr.vars, Function.comp_def] using hy
    · simp only [Typed.Constr.vars, IExpr.vars, IExpr.var, IExpr.lit, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain rfl : y = x := by simpa using hy
      exact hxp
    · simp only [Typed.Constr.lt, Typed.Constr.vars, IExpr.vars, IExpr.add, IExpr.var, IExpr.lit,
        List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hy
      obtain rfl : y = x := by simpa using hy
      exact hxp
  · obtain ⟨-, x, hk, -, -, -, hbv, hlv⟩ := borrowOk_spec (hb b hbm)
    apply param_protected
    unfold Fn.capFactsOf at hp
    rw [hk] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨fl, -, hp⟩
    rotate_right
    · -- (unit U18a) where a field lies
      simp only [Fn.fieldPosFacts, Fn.fieldAt, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp only [Typed.Constr.vars, vars_add, vars_lit, List.nil_append, List.append_nil,
          List.mem_append] at hy
      · exact hlv y hy
      · exact hbv y hy
    all_goals
      simp only [Typed.Constr.vars, vars_add, vars_lit, List.nil_append, List.append_nil, List.mem_append] at hy
    · exact hbv y hy
    · exact hlv y hy
    · rcases hy with hy | hy
      · exact hbv y hy
      · exact hlv y hy

theorem entryCaps_eq {f : Fn} (hs : f.sigOk = true) : f.sig.entryCaps = f.sig.borrow.map (·.cap) := by
  obtain ⟨-, ht, -⟩ := sigOk_spec hs
  simp [Typed.Sig.entryCaps, ht]

/-- (unit U18a) A borrowed capability comes back with the same footprint (the exit fields change
    nothing of its range). -/
theorem exitCap_fp (ι : Val) (F : TokFp) (b : Typed.Borrow) :
    Cap.fp ι F b.exitCap = Cap.fp ι F b.cap := by
  unfold Typed.Borrow.exitCap
  cases hk : b.cap.kind with
  | token t => rfl
  | bytes x =>
    funext a
    simp [Cap.fp, Cap.regions, hk, BytesCap.region]

theorem exitCap_exclusive (b : Typed.Borrow) : b.exitCap.exclusive = b.cap.exclusive := by
  unfold Typed.Borrow.exitCap
  cases hk : b.cap.kind with
  | token t => rfl
  | bytes x => simp [Typed.Cap.exclusive, hk]

theorem exitCaps_eq {f : Fn} (hs : f.sigOk = true) :
    f.sig.exitCaps = f.sig.borrow.map Typed.Borrow.exitCap := by
  obtain ⟨-, -, hg, -⟩ := sigOk_spec hs
  simp only [Typed.Sig.exitCaps, hg, List.append_nil]

/-- (unit U18a) The borrowed capabilities as they come back are separated when they were on entry:
    each has the footprint and the mode it had. -/
theorem separated_exit {ι : Val} {F : TokFp} {bs : List Typed.Borrow}
    (h : Separated ι F (bs.map (·.cap))) : Separated ι F (bs.map Typed.Borrow.exitCap) := by
  intro i j hi hj hne hex x hx hy
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map, exitCap_exclusive, exitCap_fp] at hex hx hy
  exact h i j (by simpa using hi) (by simpa using hj) hne (by simpa using hex) x
    (by simpa using hx) (by simpa using hy)

theorem fresh_nil {f : Fn} (hs : f.sigOk = true) : f.sig.fresh = [] := by
  obtain ⟨hb, -, hg, -⟩ := sigOk_spec hs
  simp only [Typed.Sig.fresh, hg, List.append_nil, List.filter_eq_nil_iff, List.mem_map,
    forall_exists_index, and_imp]
  rintro c b hbm rfl
  obtain ⟨-, x, hk, -⟩ := borrowOk_spec (hb b hbm)
  simp [hk]

/-- A capability of the profile is valid when its range is in the address space, whatever the
    memory. -/
theorem cap_valid_iff {T : TokEnv} {ι : Val} {F : TokFp} {m : Word → Byte} {c : Typed.Cap}
    {x : Typed.BytesCap} (hg : c.guard = .tt) (hk : c.kind = .bytes x) (hf : x.fields = [])
    (hh : x.heap = false) :
    Cap.valid T ι F m c ↔
      (0 ≤ x.base.eval ι ∧ 0 ≤ x.len.eval ι ∧ x.base.eval ι + x.len.eval ι ≤ 2 ^ 32) := by
  unfold Cap.valid
  simp [hg, hk, hf, hh, Constr.holds, Constr.eval]

/-- (unit U18a) A byte capability that is not on the heap is valid when its range is in the address
    space and its fields hold. -/
theorem cap_valid_bytes {T : TokEnv} {ι : Val} {F : TokFp} {m : Word → Byte} {c : Typed.Cap}
    {x : Typed.BytesCap} (hg : c.guard = .tt) (hk : c.kind = .bytes x) (hh : x.heap = false) :
    Cap.valid T ι F m c ↔
      ((0 ≤ x.base.eval ι ∧ 0 ≤ x.len.eval ι ∧ x.base.eval ι + x.len.eval ι ≤ 2 ^ 32) ∧
        ∀ fl ∈ x.fields, Cap.Field.holds ι m x fl) := by
  unfold Cap.valid
  simp [hg, hk, hh, Constr.holds, Constr.eval, and_assoc]

/-- A capability of the profile is a byte range: its footprint is its range, and it is exclusive
    exactly when it is read-write; (unit U18a) its fields are word fields over parameters. -/
theorem cap_shape {f : Fn} (hs : f.sigOk = true) {b : Typed.Borrow} (hb : b ∈ f.sig.borrow) :
    b.cap.guard = .tt ∧ ∃ x, b.cap.kind = .bytes x ∧ x.heap = false ∧
      (∀ fl ∈ x.fields, fl.byte = false ∧ ∀ y ∈ fl.ty.vars, y ∈ f.sig.params) ∧
      b.cap.exclusive = (x.mode == .rw) ∧ (∀ y ∈ x.base.vars, y ∈ f.sig.params) ∧
      (∀ y ∈ x.len.vars, y ∈ f.sig.params) := by
  obtain ⟨hbo, -⟩ := sigOk_spec hs
  obtain ⟨hg, x, hk, hh, -, hf, hbv, hlv⟩ := borrowOk_spec (hbo b hb)
  exact ⟨hg, x, hk, hh, hf, by simp [Typed.Cap.exclusive, hk], hbv, hlv⟩

/-- The permission of the signature covers each borrowed capability's range: readable, and
    writable when the borrow is read-write. -/
theorem perm_caps {f : Fn} (hs : f.sigOk = true) (T : TokEnv) (ιp : Val) (F : TokFp) (s0 : State) :
    ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x →
      BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).rd ++
        ((Sig.spec f.sig T).perm (ιp, F) s0).wr ∧
      (x.mode = .rw → BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).wr) := by
  intro b hb x hk
  obtain ⟨hg, x', hk', -, -, hex, -⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  have hreg : BytesCap.region ιp x ∈ Cap.regions ιp F b.cap := by
    simp [Cap.regions, hg, hk, Typed.Constr.eval]
  have hent : b.cap ∈ f.sig.entryCaps := by
    rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩
  cases hm : x.mode with
  | ro =>
    have hro : b.cap.exclusive = false := by simp [hex, hm]
    have hr : BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).rd := by
      show _ ∈ Sig.readRegions f.sig ιp F
      exact List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨hent, by simp [hro]⟩, hreg⟩
    exact ⟨List.mem_append_left _ hr, fun h => nomatch h⟩
  | rw =>
    have hrw : b.cap.exclusive = true := by simp [hex, hm]
    have hw : BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).wr := by
      show _ ∈ Sig.writeRegions f.sig ιp F
      exact List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨hent, hrw⟩, hreg⟩
    exact ⟨List.mem_append_right _ hw, fun _ => hw⟩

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
  obtain ⟨hregs, hpr, hcaps, -, -, -⟩ := hpre
  have hpar : ∀ y ∈ f.sig.params, ιp y = f.entryVal ιp s0 y := fun y hy =>
    (entryVal_param hn ιp s0 hy).symm
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun _ _ => rfl, fun p hp => ?_,
    fun x hx => ?_, fun p hp => ?_, fun _ b hb x hk fl hfl => ?_, fun _ hp => nomatch hp⟩
  · rcases List.mem_append.1 hp with hp | hp
    · have hp := (List.mem_filter.1 hp).1
      exact (hregs p hp).of_eq (eval_params (hi p hp) hpar)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simp [HasInt, entryVal_reg hn ιp s0 hq]
  · simp [Fn.initTy] at hp
  · simp only [Fn.globFacts, List.mem_cons, List.mem_append, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨b, hbm, hp⟩ | hp
    · exact (Typed.Constr.eval_congr _ (fun y hy => hpar y (hpv y hy))).symm.trans hpr
    rotate_left
    · -- (unit U15c) the `in` clause of a kept register, of its entry value
      obtain ⟨q, hq, x, hx, hp⟩ := keptInFacts_spec hp
      have hv : f.entryVal ιp s0 x = ((s0.reg q.1).toNat : Int) :=
        entryVal_reg hn ιp s0 (p := (q.1, x)) (Typed.lookup_mem hx)
      have he := (hregs q hq).trans (congrArg (· % 2 ^ 32) (eval_params (hi q hq) hpar))
      have hlt := (s0.reg q.1).isLt
      simp only [wordFacts, eqMod32, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [Constr.holds, Constr.eval, Typed.Constr.lt, decide_eq_true_eq, IExpr.eval_lit,
          IExpr.eval_add, IExpr.eval_sub, IExpr.eval_var, hv] <;>
        omega
    · obtain ⟨hg, x, hk, hh, hf, -, hbv, hlv⟩ := cap_shape hs hbm
      obtain ⟨⟨v1, v2, v3⟩, hfl⟩ := (cap_valid_bytes (T := T) (ι := ιp) (F := F) (m := s0.mem) hg hk hh).1
        (hcaps b.cap (by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hbm, rfl⟩))
      have e1 := eval_params hbv hpar
      have e2 := eval_params hlv hpar
      unfold Fn.capFactsOf at hp
      rw [hk] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
      rcases hp with (rfl | rfl | rfl) | ⟨fl, hfm, hp⟩
      rotate_right
      · -- (unit U18a) where a field lies, from its validity
        have h1 := hfl fl hfm
        unfold Cap.Field.holds at h1
        simp only [(hf fl hfm).1, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨w1, w2, -⟩ := h1
        simp only [Fn.fieldPosFacts, Fn.fieldAt, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] <;>
          omega
      all_goals
        simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add]
        omega
  · simp [Fn.initTy] at hp
  · have := entryVal_reg hn ιp s0 (p := (Reg.sp, x)) (Typed.lookup_mem hx)
    simp only at this
    omega
  · simp [Fn.initTy] at hp
  · -- (unit U18a) the fields hold on entry: the capabilities are valid
    obtain ⟨hg, x', hk', hh, hf, -, hbv, -⟩ := cap_shape hs hb
    rw [hk] at hk'
    cases hk'
    obtain ⟨-, hfl'⟩ := (cap_valid_bytes (T := T) (ι := ιp) (F := F) (m := s0.mem) hg hk hh).1
      (hcaps b.cap (by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩))
    have h1 := hfl' fl hfl
    unfold Cap.Field.holds at h1
    simp only [(hf fl hfl).1, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨-, -, h3⟩ := h1
    unfold fieldAddr
    rw [← eval_params hbv hpar]
    exact h3.of_eq (eval_params (hf fl hfl).2 hpar)

end NoCompiler.RV32
