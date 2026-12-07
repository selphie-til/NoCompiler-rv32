import NoCompiler.RV32.Sound.Rules
import NoCompiler.RV32.Call
import NoCompiler.RV32.Stop

/-
Calls (unit U9b): what the rule of `Fn.callAfter` gives the proof. The callee's signature has the
shape `calleeSigOk` says, the parameters are instantiated by registers' types, the entry conditions
of the callee hold of the state the call instruction makes, and the type after the call describes
the state the callee returns in.

(Unit U15b) A callee may borrow global variables (`globCap`) that the caller covers (`Fn.coverOk`).
Each of the callee's ranges then lies inside a constant-range capability of the caller of the same or
a stronger mode (`callee_cover`), so the callee's permission nests in the caller's, shared regions
included (`nest_glob`). Every range of the callee is one of its shared regions (`callee_range_sh`),
so the bytes `VerifiedImg.call_widen` newly frees are none the callee may read, and every byte the
callee may write besides its stack is a byte the caller already treats as shared, so the slots
survive the call as before. The callee's precondition holds: its ranges are valid and separated by
their numbers (`globSep`, `callee_sep`) and, being caller's shared bytes, miss both stack regions and
the window.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### Lookups and renaming (the same facts as NoCompiler/Typed/Sound/Rename.lean, for `Ty`) -/

/-- Set variables from `x` on; agree below. -/
def setFrom (ι : Val) (x : Nat) (vs : List Int) : Val := fun (y : Nat) =>
  if x ≤ y ∧ y - x < vs.length then vs[y - x]?.getD 0 else ι y

theorem setFrom_below {ι : Val} {x y : Nat} {vs : List Int} (h : y < x) : setFrom ι x vs y = ι y := by
  unfold setFrom; rw [if_neg (by omega)]

theorem setFrom_at {ι : Val} {x : Nat} {vs : List Int} (i : Nat) (h : i < vs.length) :
    setFrom ι x vs (x + i) = vs[i]?.getD 0 := by
  unfold setFrom; rw [if_pos (by omega)]; congr; omega

theorem lookup_append_of_some {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)} {a : α} {b : β}
    (h : l₁.lookup a = some b) : (l₁ ++ l₂).lookup a = some b := by
  induction l₁ with
  | nil => simp at h
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h <;> simp_all

theorem lookup_append_of_none {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)} {a : α}
    (h : l₁.lookup a = none) : (l₁ ++ l₂).lookup a = l₂.lookup a := by
  induction l₁ with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h <;> simp_all

/-- The renaming of the `out` variables: the `i`-th to `x + i`. -/
theorem lookup_rename {ys : List Var} (hnd : ys.Nodup) (x : Nat) : ∀ (n : Nat) {i : Nat}
    (hi : i < ys.length),
    ((ys.zipIdx n).map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))).lookup ys[i] =
      some (IExpr.var (x + (n + i))) := by
  induction ys with
  | nil => intro n i hi; simp at hi
  | cons y r ih =>
    intro n i hi
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.nodup_cons] at hnd
      have hne : (r[i]'(by simp at hi; omega) == y) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact hnd.1 (e ▸ List.getElem_mem _)
      simp only [List.getElem_cons_succ, hne]
      rw [ih hnd.2 (n + 1) (by simp at hi; omega), show n + 1 + i = n + (i + 1) by omega]

/-! ### The callee's signature and its instantiation -/

/-- What `calleeSigOk` says of a callee's signature. -/
structure CalleeSpec (g : Typed.Sig) : Prop where
  /-- (unit U15b) Every borrow is a global variable. -/
  borrow : ∀ b ∈ g.borrow, ∃ x, globCap b = some x
  /-- (unit U15b) The global variables may be lent together. -/
  sep : g.borrow.Pairwise fun b b' => globApart b b' = true
  take : g.take = []
  give : g.give = []
  inRegs : ∀ p ∈ g.inRegs, p.1 ≠ Reg.ra
  inScoped : ∀ p ∈ g.inRegs, ∀ y ∈ p.2.vars, y ∈ g.params
  preScoped : ∀ y ∈ g.pre.vars, y ∈ g.params
  outScoped : ∀ p ∈ g.outRegs, ∀ y ∈ p.2.vars, y ∈ g.params ∨ y ∈ g.outVars
  postScoped : ∀ y ∈ g.post.vars, y ∈ g.params ∨ y ∈ g.outVars
  outNodup : g.outVars.Nodup
  outApart : ∀ y ∈ g.outVars, y ∉ g.params

theorem globSep_pairwise : ∀ {bs : List Typed.Borrow}, globSep bs = true →
    bs.Pairwise fun b b' => globApart b b' = true
  | [], _ => List.Pairwise.nil
  | b :: bs, h => by
    simp only [globSep, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (globSep_pairwise h.2)

theorem calleeSigOk_spec {g : Typed.Sig} (h : calleeSigOk g = true) : CalleeSpec g := by
  unfold calleeSigOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hb, hsep, ht, hg, -, hin, hpre, hout, hpost, hnd, -, hap⟩ := h
  refine ⟨fun b hm => Option.isSome_iff_exists.1 (hb b hm), globSep_pairwise hsep, ht, hg,
    fun p hp => (hin p hp).1, fun p hp y hy => (hin p hp).2 y hy, hpre,
    fun p hp y hy => hout p hp y hy, fun y hy => hpost y hy, hnd, fun y hy => ?_⟩
  simpa using hap y hy

/-! ### Global variables of a callee (unit U15b) -/

/-- What `globCap` says of a borrow: an unguarded byte range of numbers, without fields, not on the
    heap, at least one byte long and inside the address space; a constant-range capability. -/
theorem globCap_spec {b : Typed.Borrow} {x : Typed.BytesCap} (h : globCap b = some x) :
    b.cap.guard = .tt ∧ b.cap.kind = .bytes x ∧ x.heap = false ∧ x.fields = [] ∧
      x.base.terms = [] ∧ x.len.terms = [] ∧ 0 ≤ x.base.const ∧ 0 < x.len.const ∧
      x.base.const + x.len.const ≤ 2 ^ 32 ∧ Cap.constRange b.cap = true := by
  unfold globCap at h
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcr, -⟩ := hc
  have hcr' := hcr
  unfold Cap.constRange at hcr'
  simp only [Bool.and_eq_true, beq_iff_eq] at hcr'
  obtain ⟨hg, hk⟩ := hcr'
  split at h
  case h_2 => cases h
  rename_i y hy
  rw [hy] at hk
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
  split at h
  case isFalse => cases h
  rename_i hc2
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hc2
  obtain ⟨⟨⟨⟨hh, hf⟩, h0⟩, h1⟩, h2⟩ := hc2
  exact ⟨hg, hy, hh, hf, hk.1, hk.2, h0, h1, h2, hcr⟩

/-- The region of a range whose base and length are numbers does not depend on the valuation. -/
theorem region_const {x : Typed.BytesCap} (hb : x.base.terms = []) (hl : x.len.terms = []) (ι : Val) :
    BytesCap.region ι x = ⟨BitVec.ofInt 32 x.base.const, x.len.const.toNat⟩ := by
  simp [BytesCap.region, IExpr.eval, hb, hl]

/-- A byte is in a global range exactly when its address is between the range's numbers. -/
theorem globCap_mem {b : Typed.Borrow} {x : Typed.BytesCap} (h : globCap b = some x) (ι : Val)
    {y : Word} : (BytesCap.region ι x).mem y ↔
      x.base.const ≤ y.toNat ∧ (y.toNat : Int) < x.base.const + x.len.const := by
  obtain ⟨-, -, -, -, hb, hl, h0, h1, h2, -⟩ := globCap_spec h
  rw [region_const hb hl, Region.mem_iff (by
    show (BitVec.ofInt 32 x.base.const).toNat + x.len.const.toNat ≤ 2 ^ 32
    rw [BitVec.toNat_ofInt]; omega)]
  show (BitVec.ofInt 32 x.base.const).toNat ≤ y.toNat ∧
    y.toNat < (BitVec.ofInt 32 x.base.const).toNat + x.len.const.toNat ↔ _
  rw [BitVec.toNat_ofInt]
  omega

/-- The regions of a global variable's capability: its range. -/
theorem globCap_regions {b : Typed.Borrow} {x : Typed.BytesCap} (h : globCap b = some x) (ι : Val)
    (F : TokFp) : Cap.regions ι F b.cap = [BytesCap.region ι x] := by
  obtain ⟨hg, hk, -⟩ := globCap_spec h
  simp [Cap.regions, hg, hk, Typed.Constr.eval]

/-- A covered range lies inside the covering one, which is read-write if the covered one is. -/
theorem coversCap_spec {b' b : Typed.Borrow} (h : coversCap b' b = true) :
    ∃ x' x, globCap b' = some x' ∧ globCap b = some x ∧ (x.mode = .rw → x'.mode = .rw) ∧
      ∀ ι ι', (BytesCap.region ι x).within (BytesCap.region ι' x') := by
  unfold coversCap at h
  split at h
  case h_2 => cases h
  rename_i x' x h1 h2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hlo⟩, hhi⟩ := h
  refine ⟨x', x, h1, h2, fun hr => ?_, fun ι ι' => ?_⟩
  · rcases hm with hm | hm
    · exact hm
    · rw [hr] at hm; cases hm
  obtain ⟨-, -, -, -, hb, hl, a0, a1, a2, -⟩ := globCap_spec h2
  obtain ⟨-, -, -, -, hb', hl', b0, b1, b2, -⟩ := globCap_spec h1
  rw [region_const hb hl, region_const hb' hl']
  unfold Region.within
  simp only
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

/-- The capabilities of a callee's signature are those of its borrows, each a global variable. -/
theorem callee_cap {g : Typed.Sig} (hok : CalleeSpec g) {c : Typed.Cap} (hc : c ∈ g.entryCaps) :
    ∃ b ∈ g.borrow, ∃ x, globCap b = some x ∧ c = b.cap := by
  simp only [Typed.Sig.entryCaps, hok.take, List.append_nil, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  obtain ⟨x, hx⟩ := hok.borrow b hb
  exact ⟨b, hb, x, hx, rfl⟩

/-- Every byte of a capability of a callee is one of its shared bytes (unit U15b): each of its
    capabilities is a global variable. -/
theorem callee_fp_sh {g : Typed.Sig} (hok : CalleeSpec g) {T : TokEnv} {ιc : Val} {F : TokFp}
    {s1 : State} {c : Typed.Cap} (hc : c ∈ g.entryCaps) {y : Word} (hy : Cap.fp ιc F c y) :
    ((Sig.spec g T).perm (ιc, F) s1).shMem y := by
  obtain ⟨r, hr, hm⟩ := hy
  obtain ⟨b, -, x, hx, rfl⟩ := callee_cap hok hc
  exact ⟨r, List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨hc, (globCap_spec hx).2.2.2.2.2.2.2.2.2⟩,
    hr⟩, hm⟩

/-- The ranges of a callee's permission are among its shared regions. -/
theorem callee_range_sh {g : Typed.Sig} (hok : CalleeSpec g) {T : TokEnv} {ιc : Val} {F : TokFp}
    {s1 : State} {y : Word}
    (hy : ∃ r ∈ ((Sig.spec g T).perm (ιc, F) s1).rd ++ ((Sig.spec g T).perm (ιc, F) s1).wr, r.mem y) :
    ((Sig.spec g T).perm (ιc, F) s1).shMem y := by
  obtain ⟨r, hr, hm⟩ := hy
  have hr' : r ∈ Sig.readRegions g ιc F ++ Sig.writeRegions g ιc F := hr
  simp only [Sig.readRegions, Sig.writeRegions, List.mem_append, List.mem_flatMap,
    List.mem_filter] at hr'
  rcases hr' with ⟨c, ⟨hc, -⟩, hrc⟩ | ⟨c, ⟨hc, -⟩, hrc⟩ <;> exact callee_fp_sh hok hc ⟨r, hrc, hm⟩

/-- The callee's capabilities may be lent together (`Separated`): `globSep` decided it on their
    numbers. -/
theorem callee_sep {g : Typed.Sig} (hok : CalleeSpec g) (ιc : Val) (F : TokFp) :
    Separated ιc F g.entryCaps := by
  have he : g.entryCaps = g.borrow.map (·.cap) := by simp [Typed.Sig.entryCaps, hok.take]
  intro i j hi hj hij hex y hyi hyj
  have hi' : i < g.borrow.length := by rw [he] at hi; simpa using hi
  have hj' : j < g.borrow.length := by rw [he] at hj; simpa using hj
  have ei : g.entryCaps[i] = g.borrow[i].cap := by simp [he]
  have ej : g.entryCaps[j] = g.borrow[j].cap := by simp [he]
  rw [ei] at hex hyi
  rw [ej] at hyj
  have hpw := List.pairwise_iff_getElem.1 hok.sep
  have hap : globApart g.borrow[i] g.borrow[j] = true ∨ globApart g.borrow[j] g.borrow[i] = true := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact .inl (hpw i j hi' hj' h)
    · exact .inr (hpw j i hj' hi' h)
  obtain ⟨xi, hxi⟩ := hok.borrow _ (List.getElem_mem hi')
  obtain ⟨xj, hxj⟩ := hok.borrow _ (List.getElem_mem hj')
  obtain ⟨-, hki, -⟩ := globCap_spec hxi
  have hrw : xi.mode = .rw := by
    simp only [Typed.Cap.exclusive, hki, beq_iff_eq] at hex
    exact hex
  obtain ⟨r1, hr1, hm1⟩ := hyi
  obtain ⟨r2, hr2, hm2⟩ := hyj
  rw [globCap_regions hxi, List.mem_singleton] at hr1
  rw [globCap_regions hxj, List.mem_singleton] at hr2
  subst hr1 hr2
  have m1 := (globCap_mem hxi ιc).1 hm1
  have m2 := (globCap_mem hxj ιc).1 hm2
  unfold globApart at hap
  rw [hxi, hxj] at hap
  simp only [hrw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hap
  rcases hap with ((⟨h, -⟩ | h) | h) | ((⟨-, h⟩ | h) | h)
  · cases h
  · omega
  · omega
  · cases h
  · omega
  · omega

theorem Ty.reg_maxVar {S : Ty} {r : Reg} {e : IExpr} (h : S.reg r = some e) : e.maxVar ≤ S.maxVar := by
  unfold Ty.reg at h
  split at h
  · cases h; simp [IExpr.maxVar, IExpr.lit]
  · exact Ty.le_maxVar_reg (p := (r, e)) (Typed.lookup_mem h)

theorem callInst0_maxVar {S : Ty} {g : Typed.Sig} {y : Var} {e : IExpr}
    (h : callInst0 S g y = some e) : e.maxVar ≤ S.maxVar := by
  unfold callInst0 at h
  split at h
  · exact Ty.reg_maxVar h
  · cases h

theorem instOf_spec {S : Ty} {g : Typed.Sig} : ∀ {ys : List Var} {θ : Subst},
    instOf S g ys = some θ →
    (∀ p ∈ θ, p.1 ∈ ys ∧ p.2.maxVar ≤ S.maxVar) ∧ ∀ y ∈ ys, ∃ e, θ.lookup y = some e
  | [], θ, h => by
    simp only [instOf, Option.some.injEq] at h
    subst h
    simp
  | y :: ys, θ, h => by
    simp only [instOf] at h
    cases hc : callInst0 S g y with
    | none => rw [hc] at h; cases h
    | some e =>
      rw [hc] at h
      cases hr : instOf S g ys with
      | none => rw [hr] at h; cases h
      | some θ' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := instOf_spec hr
        refine ⟨fun p hp => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨List.mem_cons_self .., callInst0_maxVar hc⟩
          · obtain ⟨a, b⟩ := h1 p hp
            exact ⟨List.mem_cons_of_mem _ a, b⟩
        · by_cases hzy : z = y
          · subst hzy; exact ⟨e, by simp [List.lookup]⟩
          · rcases List.mem_cons.1 hz with rfl | hz
            · exact absurd rfl hzy
            · obtain ⟨e', he'⟩ := h2 z hz
              refine ⟨e', ?_⟩
              simp only [List.lookup]
              have : (z == y) = false := by simpa using hzy
              rw [this]
              exact he'

theorem callInst_spec {S : Ty} {g : Typed.Sig} {θ : Subst} (h : callInst S g = some θ) :
    (∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ S.maxVar) ∧ ∀ y ∈ g.params, ∃ e, θ.lookup y = some e :=
  instOf_spec h

theorem Dom.apart_spec {D E : Dom} (h : Dom.apart D E = true) : ∀ x, D.mem x → ¬ E.mem x := by
  intro x hx hy
  unfold Dom.apart at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold Dom.mem at hx hy
  obtain ⟨r, hr, hxr⟩ := List.any_eq_true.1 hx
  obtain ⟨q, hq, hyq⟩ := List.any_eq_true.1 hy
  simp only [decide_eq_true_eq] at hxr hyq
  obtain ⟨⟨h1, h2⟩, h3⟩ := h r hr q hq
  have a1 := (Region.mem_iff (r := ⟨r.1, r.2⟩) h1).1 hxr
  have a2 := (Region.mem_iff (r := ⟨q.1, q.2⟩) h2).1 hyq
  simp only at a1 a2
  omega

/-- After the call, the callee's variables as the caller names them: the parameters by their
    instantiation, the `out` variables by the fresh ones, which `setFrom` sets to the callee's. -/
theorem upd_rename {θ : Subst} {m : Nat} {g : Typed.Sig} (hok : CalleeSpec g)
    (hθ1 : ∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ m)
    (hθ2 : ∀ y ∈ g.params, ∃ e, θ.lookup y = some e)
    {ι ιg' : Val} {x : Nat} (hx : m < x)
    (hag : ∀ y, y ∉ g.outVars → ιg' y = IExpr.upd ι θ y) (y : Var)
    (hy : y ∈ g.params ∨ y ∈ g.outVars) :
    IExpr.upd (setFrom ι x (g.outVars.map ιg'))
      (θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))) y = ιg' y := by
  rcases hy with hp | ho
  · obtain ⟨ey, hey⟩ := hθ2 y hp
    have hm : ey.maxVar ≤ m := (hθ1 _ (Typed.lookup_mem hey)).2
    simp only [IExpr.upd, lookup_append_of_some hey]
    rw [IExpr.eval_congr_max (fun z hz => setFrom_below (by omega))]
    rw [hag y (fun h => hok.outApart y h hp)]
    simp [IExpr.upd, hey]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hnone : θ.lookup g.outVars[i] = none :=
      Typed.lookup_none (fun p hp e => hok.outApart _ (List.getElem_mem hi) (e ▸ (hθ1 p hp).1))
    simp only [IExpr.upd, lookup_append_of_none hnone, lookup_rename hok.outNodup x 0 hi,
      Nat.zero_add, IExpr.eval_var]
    rw [setFrom_at i (by simp; omega)]
    simp [List.getElem?_eq_getElem hi]

theorem eval_rename {θ : Subst} {m : Nat} {g : Typed.Sig} (hok : CalleeSpec g)
    (hθ1 : ∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ m)
    (hθ2 : ∀ y ∈ g.params, ∃ e, θ.lookup y = some e)
    {ι ιg' : Val} {x : Nat} (hx : m < x)
    (hag : ∀ y, y ∉ g.outVars → ιg' y = IExpr.upd ι θ y) {e : IExpr}
    (he : ∀ y ∈ e.vars, y ∈ g.params ∨ y ∈ g.outVars) :
    (e.subst (θ ++ g.outVars.zipIdx.map fun p => (p.1, IExpr.var (x + p.2)))).eval
      (setFrom ι x (g.outVars.map ιg')) = e.eval ιg' := by
  rw [IExpr.eval_subst]
  exact IExpr.eval_congr e (fun y hy => upd_rename hok hθ1 hθ2 hx hag y (he y hy))

theorem holds_rename {θ : Subst} {m : Nat} {g : Typed.Sig} (hok : CalleeSpec g)
    (hθ1 : ∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ m)
    (hθ2 : ∀ y ∈ g.params, ∃ e, θ.lookup y = some e)
    {ι ιg' : Val} {x : Nat} (hx : m < x)
    (hag : ∀ y, y ∉ g.outVars → ιg' y = IExpr.upd ι θ y) {p : Constr}
    (hp : ∀ y ∈ p.vars, y ∈ g.params ∨ y ∈ g.outVars) (hh : p.holds ιg') :
    (p.subst (θ ++ g.outVars.zipIdx.map fun p => (p.1, IExpr.var (x + p.2)))).holds
      (setFrom ι x (g.outVars.map ιg')) := by
  unfold Constr.holds at hh ⊢
  rw [Typed.Constr.eval_subst]
  rw [Typed.Constr.eval_congr p (fun y hy => upd_rename hok hθ1 hθ2 hx hag y (hp y hy))]
  exact hh

/-! ### The type after the call describes the state the callee returns in -/

theorem Fn.freshAt_gt (f : Fn) (S : Ty) : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega

theorem Fn.freshAt_ge (f : Fn) (S : Ty) : f.fresh ≤ f.freshAt S := by unfold Fn.freshAt; omega

/-- (unit U18a) A function without fields has nothing for `Holds.fields` to say. -/
theorem fieldsHold_of_fieldless {f : Fn} (h : f.fieldless = true) {ι : Val} {m : Word → Byte} :
    f.FieldsHold ι m := by
  intro b hb x hk fl hfl
  unfold Fn.fieldless at h
  have := List.all_eq_true.1 h b hb
  rw [hk] at this
  simp only [List.isEmpty_iff] at this
  rw [this] at hfl
  cases hfl

/-- **After a call.** The callee returned in `s2`: the registers it keeps are as they were, its
    `out` registers and exit constraint are as its signature says (under a valuation `ιg'` that
    agrees with the instantiation off the `out` variables), and the words of the slots are
    unchanged. Then the type `afterCall` makes describes `s2` under the valuation that gives the
    renamed `out` variables the callee's values. -/
theorem afterCall_holds {f : Fn} {ι0 : Val} {S : Ty} {s s2 : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) {g : Typed.Sig} (hok : CalleeSpec g) {θ : Subst}
    (hθ : callInst S g = some θ) {ιg' : Val}
    (hag : ∀ y, y ∉ g.outVars → ιg' y = IExpr.upd ι θ y)
    (hregs : Sig.RegsHave ιg' s2 g.outRegs) (hpost : g.post.holds ιg')
    (hkept : ∀ r ∈ preservedRegs, s2.reg r = s.reg r)
    (hslots : ∀ p ∈ S.slots, ∀ x, f.spVar = some x →
      read32 s2.mem (BitVec.ofInt 32 (ι x + p.1)) = read32 s.mem (BitVec.ofInt 32 (ι x + p.1)))
    (hfl : f.FieldsHold ι0 s2.mem) :
    Holds f ι0 (f.afterCall S g θ) s2 (setFrom ι (f.freshAt S) (g.outVars.map ιg')) := by
  obtain ⟨hθ1, hθ2⟩ := callInst_spec hθ
  have hx : S.maxVar < (f.freshAt S : Nat) := f.freshAt_gt S
  have hxf : f.fresh ≤ (f.freshAt S : Nat) := f.freshAt_ge S
  have hbelow : ∀ y : Nat, y < (f.freshAt S : Nat) → setFrom ι (f.freshAt S) (g.outVars.map ιg') y = ι y :=
    fun y hy => setFrom_below hy
  have hsp : s2.reg Reg.sp = s.reg Reg.sp := hkept _ (by decide)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun y hy => ?_, fun p hp y hy => ?_,
    fun y hy => ?_, fun p hp y hy => ?_, hfl⟩
  · simp only [Fn.afterCall, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨hp, hpr⟩
    · exact (hregs q hq).of_eq (eval_rename hok hθ1 hθ2 hx hag (hok.outScoped q hq)).symm
    · have hr : preservedRegs.contains p.1 = true := hpr
      have hr' : p.1 ∈ preservedRegs := List.contains_iff_mem.1 hr
      rw [hkept _ hr']
      exact (h.regs p hp).of_eq (IExpr.eval_congr_max (fun z hz => by
        have := Ty.le_maxVar_reg hp
        exact (hbelow z (by omega)).symm))
  · simp only [Fn.afterCall, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact holds_rename hok hθ1 hθ2 hx hag (fun y hy => hok.postScoped y hy) hpost
    · exact (Typed.Constr.holds_congr (fun z hz => by
        have := Ty.le_maxVar_fact hp
        exact (hbelow z (by omega)))).2 (h.facts p hp)
  · exact (holds_congr_vars (fun y hy => (hbelow y (Nat.lt_of_lt_of_le (hpf y (hgv p hp y hy)) hxf)).symm)).1
      (h.glob p hp)
  · rw [hbelow y (Nat.lt_of_lt_of_le (hpf y hy) hxf)]
    exact h.prot y hy
  · have hp' : p ∈ S.slots := hp
    obtain ⟨r1, r2, r3⟩ := h.slots p hp' y hy
    have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hslots p hp' y hy]
    exact ⟨r1, r2, r3.of_eq (IExpr.eval_congr_max (fun z hz => by
      have := Ty.le_maxVar_slot hp'
      exact (hbelow z (by omega)).symm))⟩
  · have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hsp]
    exact h.spLe y hy
  · have hp' : p ∈ S.slots := hp
    have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hsp]
    exact h.slotsAbove p hp' y hy

/-! ### The call instruction -/

/-- The call instruction jumps to the target the rule computed, and links the next instruction. -/
theorem call_exec {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {k : Nat} {i : Instr} {len : Nat}
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) (hc : i.effect = Effect.call) {t : Word}
    (hT : f.callTarget k S i = some t) (ht : t.toNat % 2 = 0) :
    exec i len s = some ((s.setReg Reg.ra (s.pc + BitVec.ofNat 32 len)).setPc t) := by
  rcases effect_call hc with ⟨off, rfl⟩ | ⟨rs1, off, rfl⟩
  · simp only [Fn.callTarget, Option.some.injEq] at hT
    simp only [exec, jumpTo, hpc, hT]
    rw [if_pos (by unfold aligned; exact ht)]
  · simp only [Fn.callTarget] at hT
    cases hr : S.reg rs1 with
    | none => rw [hr] at hT; cases hT
    | some e =>
      rw [hr] at hT
      simp only [Option.bind_some] at hT
      split at hT
      · rename_i hte
        simp only [Option.some.injEq] at hT
        have hv := h.reg hr
        have hnil : e.terms = [] := List.isEmpty_iff.1 hte
        have hw : s.reg rs1 = BitVec.ofInt 32 e.const := by
          apply BitVec.eq_of_toNat_eq
          unfold HasInt at hv
          have : e.eval ι = e.const := by simp [IExpr.eval, hnil]
          rw [this] at hv
          rw [BitVec.toNat_ofInt]
          have := (s.reg rs1).isLt
          omega
        simp only [exec, jumpTo, hw, hT]
        rw [if_pos (by unfold aligned; exact ht)]
      · cases hT

/-- The stack at a call: sp is 16-aligned and in `[sp₀ − stack + g.stack, sp₀]`. -/
theorem callStack_sound {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι : Val} {g : Typed.Sig}
    (h : Holds f ι0 S s ι) (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hc : f.callStackOk S g = true) :
    (s0.reg Reg.sp).toNat - f.sig.stack + g.stack ≤ (s.reg Reg.sp).toNat ∧
      (s.reg Reg.sp).toNat ≤ (s0.reg Reg.sp).toNat ∧ (s.reg Reg.sp).toNat % 16 = 0 := by
  cases hx : f.spVar with
  | none => simp [Fn.callStackOk, hx] at hc
  | some x =>
    cases hr : S.reg Reg.sp with
    | none => simp [Fn.callStackOk, hx, hr] at hc
    | some es =>
      simp only [Fn.callStackOk, hx, hr, Bool.and_eq_true] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have h' := h.addFacts (ps := f.spFacts) (spFacts_holds hsp hal hstk)
      have g1 := h'.ent c1
      have g2 := h'.ent c2
      have g3 := h'.ent c3
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit,
        IExpr.eval_var] at g1 g2 g3
      have hx0 := hsp x hx
      have hlt := (s0.reg Reg.sp).isLt
      have hsr := h.reg hr
      unfold HasInt at hsr
      have hsl := (s.reg Reg.sp).isLt
      have hspn : (s.reg Reg.sp).toNat = es.eval ι := by omega
      refine ⟨by omega, by omega, ?_⟩
      have : ((s.reg Reg.sp).toNat : Int) % 16 = 0 := by rw [hspn]; exact g3
      omega

/-! ### The callee is entered, and the caller's permission holds its run -/

/-- The callee's precondition at the call: its `in` registers and entry constraint as the rule
    checked, its stack below sp, and its capabilities, global variables (unit U15b), valid and
    separated by their numbers and clear of its stack region and of the window, since they are
    shared bytes (`hsh`). -/
theorem callee_pre {g : Typed.Sig} (hok : CalleeSpec g) {T : TokEnv} {ιc : Val} {F : TokFp} {s1 : State}
    (hin : Sig.RegsHave ιc s1 g.inRegs) (hpre : g.pre.holds ιc)
    (hn : g.stack ≤ (s1.reg Reg.sp).toNat)
    (hio : ∀ x, (Spec.stackRegion s1 g.stack).mem x → ¬ ioMem x)
    (hsh : ∀ x, ((Sig.spec g T).perm (ιc, F) s1).shMem x →
      ¬ (Spec.stackRegion s1 g.stack).mem x ∧ ¬ ioMem x) : (Sig.spec g T).pre (ιc, F) s1 := by
  show Sig.Pre g T ιc F s1
  refine ⟨hin, hpre, fun c hc => ?_, callee_sep hok ιc F,
    fun c hc x hx => (hsh x (callee_fp_sh hok hc hx)).1, hn,
    fun c hc x hx => (hsh x (callee_fp_sh hok hc hx)).2, hio⟩
  obtain ⟨b, -, x, hx, rfl⟩ := callee_cap hok hc
  obtain ⟨hg, hk, hh, hf, hb, hl, h0, h1, h2, -⟩ := globCap_spec hx
  rw [cap_valid_iff hg hk hf hh]
  simp only [IExpr.eval, hb, hl, List.map_nil, List.sum_nil, Int.add_zero]
  omega

/-- The permission of a caller's signature has the region of each global variable it borrows: a
    range (writable when read-write) and a shared region. -/
theorem perm_globs {f : Fn} (hs : f.sigOk = true) (T : TokEnv) (ιp : Val) (F : TokFp) (s0 : State) :
    ∀ b ∈ f.sig.borrow, ∀ x, globCap b = some x →
      BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).rd ++
        ((Sig.spec f.sig T).perm (ιp, F) s0).wr ∧
      (x.mode = .rw → BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).wr) ∧
      BytesCap.region ιp x ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).sh := by
  intro b hb x hx
  obtain ⟨-, hk, -, -, -, -, -, -, -, hcr⟩ := globCap_spec hx
  obtain ⟨h1, h2⟩ := perm_caps hs T ιp F s0 b hb x hk
  refine ⟨h1, h2, ?_⟩
  show _ ∈ Sig.sharedRegions f.sig ιp F
  exact List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2
    ⟨by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩, hcr⟩,
    by rw [globCap_regions hx]; exact List.mem_singleton_self _⟩

/-- A region of a callee's capability lies inside a region of the caller's permission that covers it
    (`coverOk`): a range, writable when the capability is exclusive, and shared. -/
theorem callee_cover {f : Fn} {g : Typed.Sig} (hok : CalleeSpec g) (hcov : f.coverOk g = true)
    {P : Perm} {ιp : Val}
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, globCap b = some x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr) ∧
      BytesCap.region ιp x ∈ P.sh)
    {ιc : Val} {F : TokFp} {c : Typed.Cap} (hc : c ∈ g.entryCaps) {r : Region}
    (hr : r ∈ Cap.regions ιc F c) :
    ∃ r' ∈ P.rd ++ P.wr, r.within r' ∧ (c.exclusive = true → r' ∈ P.wr) ∧ r' ∈ P.sh := by
  obtain ⟨b, hb, x, hx, rfl⟩ := callee_cap hok hc
  rw [globCap_regions hx, List.mem_singleton] at hr
  subst hr
  unfold Fn.coverOk at hcov
  simp only [List.all_eq_true, List.any_eq_true] at hcov
  obtain ⟨b', hb', hcv⟩ := hcov b hb
  obtain ⟨x', x2, hx', hx2, hm, hw⟩ := coversCap_spec hcv
  rw [hx] at hx2
  cases hx2
  obtain ⟨h1, h2, h3⟩ := hP b' hb' x' hx'
  refine ⟨_, h1, hw ιc ιp, fun he => h2 (hm ?_), h3⟩
  obtain ⟨-, hk, -⟩ := globCap_spec hx
  simp only [Typed.Cap.exclusive, hk, beq_iff_eq] at he
  exact he

/-- **The callee's permission nests in the caller's** (unit U15b): its stack region lies inside the
    caller's (`hstk`, from `nest_call`), each of its ranges inside a global variable of the caller
    that covers it, and its shared bytes are the caller's. -/
theorem nest_glob {f : Fn} {g : Typed.Sig} (hok : CalleeSpec g) (hcov : f.coverOk g = true)
    {P : Perm} {ιp : Val}
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, globCap b = some x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr) ∧
      BytesCap.region ιp x ∈ P.sh)
    {T : TokEnv} {ιc : Val} {F : TokFp} {s1 : State}
    (hstk : Perm.Nest { rd := [], wr := [], stk := Spec.stackRegion s1 g.stack } P) :
    ((Sig.spec g T).perm (ιc, F) s1).Nest P := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, hstk.gStk, hstk.pStk, hstk.lo, hstk.hi, fun y hy => ?_⟩
  · have hr' : r ∈ Sig.readRegions g ιc F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    obtain ⟨r', h1, h2, -⟩ := callee_cover hok hcov hP (List.mem_filter.1 hc).1 hrc
    exact ⟨r', h1, h2⟩
  · have hr' : r ∈ Sig.writeRegions g ιc F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    obtain ⟨r', -, h2, h3, -⟩ := callee_cover hok hcov hP (List.mem_filter.1 hc).1 hrc
    exact ⟨r', h3 (List.mem_filter.1 hc).2, h2⟩
  · obtain ⟨r, hr, hm⟩ := hy
    have hr' : r ∈ Sig.sharedRegions g ιc F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    obtain ⟨r', -, h2, -, h4⟩ := callee_cover hok hcov hP (List.mem_filter.1 hc).1 hrc
    exact ⟨r', h4, Region.mem_of_within hm h2⟩

/-- The callee's stack region misses the peripheral window when the caller's does: it lies inside
    it (`Perm.Nest`). -/
theorem callee_io {Pg P : Perm} {s0 : State} {sf : Nat} (hN : Pg.Nest P)
    (hP : P.stk = Spec.stackRegion s0 sf) (hio : ∀ x, (Spec.stackRegion s0 sf).mem x → ¬ ioMem x) :
    ∀ x, Pg.stk.mem x → ¬ ioMem x := fun x hx => hio x (hP ▸ hN.stk_mem hx)

theorem stackRegion_base {s : State} {n : Nat} (h : n ≤ (s.reg Reg.sp).toNat) :
    (Spec.stackRegion s n).base.toNat = (s.reg Reg.sp).toNat - n := by
  have := (s.reg Reg.sp).isLt
  simp only [Spec.stackRegion]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The callee's stack region, `[sp - g.stack, sp)`, lies inside the caller's, and it asks for no
    range of the caller. -/
theorem nest_call {P : Perm} {s0 s1 : State} {sf gs : Nat} (hP : P.stk = Spec.stackRegion s0 sf)
    (hsf : sf ≤ (s0.reg Reg.sp).toNat) (h1 : (s0.reg Reg.sp).toNat - sf + gs ≤ (s1.reg Reg.sp).toNat)
    (h2 : (s1.reg Reg.sp).toNat ≤ (s0.reg Reg.sp).toNat) :
    Perm.Nest { rd := [], wr := [], stk := Spec.stackRegion s1 gs } P := by
  have l0 := (s0.reg Reg.sp).isLt
  have bg := stackRegion_base (s := s1) (n := gs) (by omega)
  have bp := stackRegion_base (s := s0) (n := sf) hsf
  refine ⟨fun r hr => absurd hr (List.not_mem_nil), fun r hr => absurd hr (List.not_mem_nil), ?_, ?_, ?_, ?_,
    fun x ⟨r, hr, _⟩ => absurd hr List.not_mem_nil⟩
  · show (Spec.stackRegion s1 gs).base.toNat + gs < 2 ^ 32
    omega
  · rw [hP]; show (Spec.stackRegion s0 sf).base.toNat + sf < 2 ^ 32
    omega
  · rw [hP]; show (Spec.stackRegion s0 sf).base.toNat ≤ (Spec.stackRegion s1 gs).base.toNat
    omega
  · rw [hP]
    show (Spec.stackRegion s1 gs).base.toNat + gs ≤ (Spec.stackRegion s0 sf).base.toNat + sf
    omega

/-! ### The call, as one macro step -/

/-- **A call.** From a state the point's type describes, the call instruction the rule accepts
    enters a callee of the table, which is verified and whose region and stack the caller's hold
    (`Perm.Nest`), and when the callee returns the state is at the next instruction, described by
    the type after the call. (Unit U20c) The callee may also reach one of its stops, each of which
    is one of this function's and outside `D`: the run then leaves `D` at a stop of this function. -/
theorem call_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {F : TokFp} {ι0 : Val} {S S' : Ty}
    {s s0 : State} {ι : Val} {P : Perm} {k : Nat} {d : Decoded}
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hstkio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x)
    (hstksh : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ P.shMem x)
    (hshio : ∀ x, P.shMem x → ¬ ioMem x) {ιp : Val}
    (hglob : ∀ b ∈ f.sig.borrow, ∀ x, globCap b = some x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr) ∧
      BytesCap.region ιp x ∈ P.sh)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) (hev : f.entry.toNat % 2 = 0)
    (hsz : 2 * f.size < 2 ^ 32) (hk : k < f.size)
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) (hf : c.fetch s.pc = some d)
    (hlen : d.len = 2 ∨ d.len = 4) (hk' : k + d.len / 2 < f.size) (hDf : f.dom.sub D)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, MeetsStop c Dg t T g Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (hc : d.instr.effect = Effect.call) (hs : f.callAfter k S d.instr = some S') :
    Reach c P D (fun s2 => Lands f ι0 ι s2 [(k + d.len / 2, S')] ∨
      (¬ InD D s2 ∧ s2.pc ∈ f.stops)) s := by
  unfold Fn.callAfter at hs
  rcases hT : f.callTarget k S d.instr with _ | t
  · rw [hT] at hs; cases hs
  rw [hT] at hs
  dsimp only at hs
  rcases hL : f.callees.lookup t with _ | ⟨g, Dg⟩
  · rw [hL] at hs; cases hs
  rw [hL] at hs
  dsimp only at hs
  rcases hI : callInst S g with _ | θ
  · rw [hI] at hs; cases hs
  rw [hI] at hs
  dsimp only at hs
  split at hs
  case isFalse => cases hs
  rename_i hcond
  simp only [Option.some.injEq] at hs
  subst hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hsig, hcov⟩, ht⟩, hap⟩, hinr⟩, hpre⟩, hstkok⟩, hfless⟩ := hcond
  have hok := calleeSigOk_spec hsig
  obtain ⟨hθ1, hθ2⟩ := callInst_spec hI
  obtain ⟨⟨Sg, hmeets, hSg⟩, hsub⟩ := hcalls t g Dg hL
  have hex := call_exec (len := d.len) h hpc hc hT ht
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = (s.setReg Reg.ra (s.pc + BitVec.ofNat 32 d.len)).setPc t := ⟨_, rfl⟩
  rw [← hs1] at hex
  have hr1 : ∀ r, r ≠ Reg.ra → s1.reg r = s.reg r := fun r hr => by
    rw [hs1, State.reg_setPc]; exact State.reg_setReg_ne s hr _
  have hra1 : s1.reg Reg.ra = f.pcOf (k + d.len / 2) := by
    rw [hs1, State.reg_setPc, State.reg_setReg_self s (by decide), hpc]
    exact Fn.pcOf_len k hlen
  have hmem1 : s1.mem = s.mem := by rw [hs1]; exact State.mem_setReg s _ _
  have hpc1 : s1.pc = t := by rw [hs1]; rfl
  have hsp1 : s1.reg Reg.sp = s.reg Reg.sp := hr1 _ (by decide)
  have hspok := spOk_same hstkP hstkle h hsp hspv hsp1
  obtain ⟨cs1, cs2, cs3⟩ := callStack_sound h hsp hal hstkle hstkok
  have hin1 : InstrOk P d.instr s := by
    rcases effect_call hc with ⟨off, hi⟩ | ⟨rs1, off, hi⟩ <;> rw [hi] <;> trivial
  have hdom : (f.dom).mem (f.pcOf (k + d.len / 2)) := Fn.pcOf_mem hsz hk'
  have hnd : ¬ Dg.mem (f.pcOf (k + d.len / 2)) := Dom.apart_spec hap _ hdom
  refine .step (hDf _ (by rw [hpc]; exact Fn.pcOf_mem hsz hk)) ⟨s1, .exec hf hin1 hex hspok
    (Perm.Havoc.refl _ _ _)⟩ (fun s1' hst' => ?_)
  obtain ⟨s1'', hx1, -, hh⟩ := Step.inv hf hst'
  rw [hex] at hx1; cases hx1
  -- the callee is entered from `s1'`: the call's result, but for the bytes of the peripheral window
  -- and of the shared regions
  have hr1' : ∀ r, s1'.reg r = s1.reg r := fun r => by simp only [State.reg, hh.regs]
  replace hr1 : ∀ r, r ≠ Reg.ra → s1'.reg r = s.reg r := fun r hr => (hr1' r).trans (hr1 r hr)
  replace hra1 : s1'.reg Reg.ra = f.pcOf (k + d.len / 2) := (hr1' _).trans hra1
  have hmem1 : ∀ x, ¬ ioMem x → ¬ P.shMem x → s1'.mem x = s.mem x := fun x hx hxs => by
    rw [hh.mem_of_sp hsp1 x hx hxs, hmem1]
  replace hpc1 : s1'.pc = t := hh.pc.trans hpc1
  replace hsp1 : s1'.reg Reg.sp = s.reg Reg.sp := (hr1' _).trans hsp1
  -- the callee's entry
  let ιc : Val := IExpr.upd ι θ
  have hinreg : Sig.RegsHave ιc s1' g.inRegs := by
    intro p hp
    have hpp := hinr p hp
    cases hr : S.reg p.1 with
    | none => rw [hr] at hpp; cases hpp
    | some e =>
      rw [hr] at hpp
      have hv := (h.reg hr).congr' (ι' := ι) (e' := p.2.subst θ) (h.entEq hpp)
      rw [hr1 p.1 (hok.inRegs p hp)]
      unfold HasInt at hv ⊢
      rw [IExpr.eval_subst] at hv
      exact hv
  have hprec : g.pre.holds ιc := by
    have := h.ent hpre
    unfold Constr.holds at this ⊢
    rw [Typed.Constr.eval_subst] at this
    exact this
  have hn : g.stack ≤ (s1'.reg Reg.sp).toNat := by rw [hsp1]; omega
  have hentry : Entry Dg t s1' :=
    ⟨hpc1, by rw [hra1]; exact hnd, by rw [hra1]; exact Fn.pcOf_aligned hev _,
      by rw [hsp1]; unfold aligned; exact cs3⟩
  have hN : ((Sig.spec g T).perm (ιc, F) s1').Nest P :=
    nest_glob hok hcov hglob
      (nest_call hstkP hstkle (by rw [hsp1]; exact cs1) (by rw [hsp1]; exact cs2))
  have hgio : ∀ x, (Spec.stackRegion s1' g.stack).mem x → ¬ ioMem x := callee_io hN hstkP hstkio
  -- the callee's shared bytes (its global variables) are the caller's, so off the caller's stack
  -- region, which holds the callee's, and off the window
  have hgsh : ∀ x, ((Sig.spec g T).perm (ιc, F) s1').shMem x →
      ¬ (Spec.stackRegion s1' g.stack).mem x ∧ ¬ ioMem x := fun x hx =>
    ⟨fun hm => hstksh x (hstkP ▸ hN.stk_mem hm) (hN.sh x hx), hshio x (hN.sh x hx)⟩
  -- the caller's shared regions may change while the callee runs (`VerifiedImg.call_widen`): the
  -- callee reads no byte of them it does not share, since its ranges are shared bytes (its global
  -- variables) and its stack region is in the caller's
  refine VerifiedImgStop.call_widen hmeets (ιc, F) hentry (callee_pre hok hinreg hprec hn hgio hgsh)
    hn hsub hN (fun x hx => ⟨fun hr => hx.2 (callee_range_sh hok hr),
      fun hm => hstksh x (hstkP ▸ hN.stk_mem hm) hx.1, hshio x hx.1⟩)
    (fun s2 ⟨u, hagu, hds, hm⟩ => .done ?_)
  -- (unit U20c) the callee reaches one of its stops: one of this function's, outside `D`
  rcases hds with hd | hds
  case inr =>
    have hpc2 : s2.pc ∈ Sg := hagu.pc ▸ hds
    exact .inr ⟨(hSg _ hpc2).2, (hSg _ hpc2).1⟩
  refine .inl ?_
  obtain ⟨hpc2, hpres, ιg', F', hag, hregs, hpost, -⟩ := hd
  have hr2 : ∀ r, s2.reg r = u.reg r := fun r => (hagu.reg r).symm
  have hm2 : ∀ x, ¬ (Spec.stackRegion s1' g.stack).mem x → ¬ ioMem x → ¬ P.shMem x →
      s2.mem x = s.mem x := fun x hx hxi hxs => by
    rw [← hagu.mem x (fun hn => hxs hn.1), ← hmem1 x hxi hxs]
    refine hm x (fun hw => ?_)
    rcases hw with ⟨r, hr, hmr⟩ | hw | hw | hw
    · exact hxs (hN.sh x (callee_range_sh hok ⟨r, List.mem_append_right _ hr, hmr⟩))
    · exact hx hw
    · exact hxi hw
    · exact hxs (hN.sh x hw)
  refine ⟨(k + d.len / 2, f.afterCall S g θ), List.mem_singleton_self _, ?_,
    setFrom ι (f.freshAt S) (g.outVars.map ιg'), ?_, fun x hx => ?_⟩
  · rw [← hagu.pc, hpc2, hra1]
  · refine afterCall_holds hpf hgv h hok hI hag (fun p hp => by rw [hr2]; exact hregs p hp) hpost
      (fun r hr => ?_) (fun p hp x hx => ?_) (fieldsHold_of_fieldless hfless)
    · have hne : r ≠ Reg.ra := by
        have : ∀ r ∈ preservedRegs, r ≠ Reg.ra := by decide
        exact this r hr
      rw [hr2, hpres r hr, hr1 r hne]
    · obtain ⟨r1, r2, -⟩ := h.slots p hp x hx
      have hsa := h.slotsAbove p hp x hx
      unfold read32
      congr 1
      refine readLE_congr _ _ 4 _ (fun i hi => hm2 _ ?_
        (hstkio _ (slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi).1)
        (hstksh _ (slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi).1))
      obtain ⟨-, hv⟩ := slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi
      have hb := stackRegion_base (s := s1') (n := g.stack) (by omega)
      have hsz' : (Spec.stackRegion s1' g.stack).size = g.stack := rfl
      have := (s.reg Reg.sp).isLt
      rw [Region.mem_iff (by rw [hsz', hb, hsp1]; omega), hsz', hb, hsp1]
      omega
  · have := f.freshAt_ge S
    exact setFrom_below (by omega)

end NoCompiler.RV32
