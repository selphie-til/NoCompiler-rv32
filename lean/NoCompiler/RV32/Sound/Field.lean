import NoCompiler.RV32.Sound.Stack

/-
The word fields of the borrowed ranges (unit U18a, docs/rv32/u18-loaded-ptr-design.md, (a1)): what the
checker's rules give the proof.

A field holds at every point (`Holds.fields`): the word at `base + off` is `int(ty)`. It lies in its
range (`fieldPosFacts`, part of `globFacts`), so its bytes are clear of the stack region and the
peripheral window (`Sig.Pre`), and of every shared region (the checker's `fieldsOk`): no havoc changes
them (`fields_clear`). A store into a borrowed range misses them (`store_fields`): the checker shows
that it misses the fields of the range it lies in, and the range is read-write, so it meets no other
range (`Separated`). A 4-byte load whose address is a field's reads the field (`fieldTy_sound`). At the
return the fields give the exit fields (`Holds.field_holds`).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- No wrap-around: a word of the region `[y, y + n)` of the address space (`Region.mem`) lies in
    it as a natural number, when the region does not run past 2^32. -/
theorem mem_nat {x y : Word} {n : Nat} (hy : y.toNat + n ≤ 2 ^ 32) (h : (x - y).toNat < n) :
    y.toNat ≤ x.toNat ∧ x.toNat < y.toNat + n := by
  have hx := x.isLt
  have hy' := y.isLt
  rw [BitVec.toNat_sub] at h
  omega

/-- A word of the region `[B, B + N)` of a range inside the address space lies in it as an
    integer: no wrap-around. -/
theorem mem_int {B N : Int} (h0 : 0 ≤ B) (h1 : 0 ≤ N) (h2 : B + N ≤ 2 ^ 32) {x : Word}
    (h : (x - BitVec.ofInt 32 B).toNat < N.toNat) : B ≤ x.toNat ∧ (x.toNat : Int) < B + N := by
  have hy2 : (BitVec.ofInt 32 B).toNat = (B % 2 ^ 32).toNat := by simp [BitVec.toNat_ofInt]
  have a2 := mem_nat (x := x) (y := BitVec.ofInt 32 B) (n := N.toNat) (by rw [hy2]; omega) h
  rw [hy2] at a2
  have := x.isLt
  omega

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

/-- The facts of every point hold under the entry valuation too: they mention protected variables only. -/
theorem Holds.glob0 {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) : ∀ p ∈ f.globFacts, p.holds ι0 :=
  fun p hp => (holds_congr_vars (fun y hy => h.prot y (hgv p hp y hy))).1 (h.glob p hp)

/-- A query against the facts of every point alone holds where they do. -/
theorem ent_glob {f : Fn} {ι : Val} (hg : ∀ p ∈ f.globFacts, p.holds ι) {ψ : Constr}
    (he : f.ent { regs := [], facts := [] } ψ = true) : ψ.holds ι :=
  ent_sound he (by
    intro p hp
    simp only [Fn.sty, STy.hyps, List.filterMap_nil, List.append_nil] at hp
    exact hg p hp)

/-- What the facts of every point say of a borrowed range and of one of its fields. -/
theorem field_facts {f : Fn} {ι : Val} (hg : ∀ p ∈ f.globFacts, p.holds ι) {b : Typed.Borrow}
    (hb : b ∈ f.sig.borrow) {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) :
    0 ≤ x.base.eval ι ∧ 0 ≤ x.len.eval ι ∧ x.base.eval ι + x.len.eval ι ≤ 2 ^ 32 ∧
      ∀ fl ∈ x.fields, (fl.off : Int) + 4 ≤ x.len.eval ι ∧ (x.base.eval ι + fl.off) % 4 = 0 := by
  have hmem : ∀ p, p ∈ Fn.capFactsOf b → p.holds ι := fun p hp =>
    hg p (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hp⟩)))
  have g1 := hmem (.le (.lit 0) x.base) (by simp [Fn.capFactsOf, hk])
  have g2 := hmem (.le (.lit 0) x.len) (by simp [Fn.capFactsOf, hk])
  have g3 := hmem (.le (x.base.add x.len) (.lit (2 ^ 32))) (by simp [Fn.capFactsOf, hk])
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at g1 g2 g3
  refine ⟨g1, g2, g3, fun fl hfl => ?_⟩
  have g4 := hmem (.le (.lit ((fl.off : Int) + 4)) x.len) (by
    simp only [Fn.capFactsOf, hk, List.mem_append, List.mem_flatMap]
    exact .inr ⟨fl, hfl, by simp [Fn.fieldPosFacts]⟩)
  have g5 := hmem (.dvd 4 (Fn.fieldAt x fl)) (by
    simp only [Fn.capFactsOf, hk, List.mem_append, List.mem_flatMap]
    exact .inr ⟨fl, hfl, by simp [Fn.fieldPosFacts]⟩)
  simp only [Fn.fieldAt, Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit,
    IExpr.eval_add] at g4 g5
  exact ⟨g4, g5⟩

/-- A byte of a field, where it is: in the field's range, `base + off + i` as a number. -/
theorem fieldByte_spec {f : Fn} {ι : Val} (hg : ∀ p ∈ f.globFacts, p.holds ι) {y : Word}
    (hy : f.FieldByte ι y) :
    ∃ b ∈ f.sig.borrow, ∃ x, b.cap.kind = .bytes x ∧ ∃ fl ∈ x.fields, ∃ i : Nat, i < 4 ∧
      0 ≤ x.base.eval ι ∧ (fl.off : Int) + 4 ≤ x.len.eval ι ∧ x.base.eval ι + x.len.eval ι ≤ 2 ^ 32 ∧
      (y.toNat : Int) = x.base.eval ι + fl.off + i ∧
      (Region.mk (BitVec.ofInt 32 (x.base.eval ι)) (x.len.eval ι).toNat).mem y := by
  obtain ⟨b, hb, x, hk, fl, hfl, i, hi, rfl⟩ := hy
  obtain ⟨h0, -, h2, hf⟩ := field_facts hg hb hk
  obtain ⟨h3, -⟩ := hf fl hfl
  have ha : (fieldAddr ι x fl).toNat = (x.base.eval ι + fl.off).toNat := by
    unfold fieldAddr; rw [BitVec.toNat_ofInt]; omega
  refine ⟨b, hb, x, hk, fl, hfl, i, hi, h0, h3, h2, ?_,
    mem_region (E := x.base.eval ι + fl.off) h0 (by omega) (by omega) h2 ha⟩
  rw [toNat_add_ofNat _ _ (by omega), ha]
  omega

/-- A field's bytes depend on the parameters only. -/
theorem fieldByte_params {f : Fn} (hs : f.sigOk = true) {ι ι' : Val}
    (h : ∀ y ∈ f.sig.params, ι y = ι' y) {y : Word} (hy : f.FieldByte ι y) : f.FieldByte ι' y := by
  obtain ⟨b, hb, x, hk, fl, hfl, i, hi, rfl⟩ := hy
  obtain ⟨-, x', hk', -, -, -, hbv, -⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  exact ⟨b, hb, x, hk, fl, hfl, i, hi, by unfold fieldAddr; rw [eval_params hbv h]⟩

/-- The footprint of a borrowed capability under `ι` is its range. -/
theorem fp_of_region {f : Fn} (hs : f.sigOk = true) {ι : Val} {F : TokFp} {b : Typed.Borrow}
    (hb : b ∈ f.sig.borrow) {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) {y : Word}
    (hy : (Region.mk (BitVec.ofInt 32 (x.base.eval ι)) (x.len.eval ι).toNat).mem y) : Cap.fp ι F b.cap y := by
  obtain ⟨hg, -⟩ := cap_shape hs hb
  exact ⟨BytesCap.region ι x, by simp [Cap.regions, hg, hk, Typed.Constr.eval], hy⟩

/-- **The fields are clear of what may change by itself.** The bytes of a field lie in its range,
    which `Sig.Pre` keeps off the stack region and the peripheral window, and the checker shows that
    they miss every constant range, the shared regions (`fieldsOk`). -/
theorem fields_clear {f : Fn} (hs : f.sigOk = true) (hfo : f.fieldsOk = true) {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : State} (hpre : Sig.Pre f.sig T ιp F s0) {ι0 : Val}
    (hg : ∀ p ∈ f.globFacts, p.holds ι0) (hpar : ∀ y ∈ f.sig.params, ι0 y = ιp y) :
    f.FieldsClear ι0 s0 ((Sig.spec f.sig T).perm (ιp, F) s0) := by
  intro y hy
  obtain ⟨-, -, -, -, hstk, -, hio, -⟩ := hpre
  obtain ⟨b, hb, x, hk, fl, hfl, i, hi, h0, h3, h2, hyv, hreg⟩ := fieldByte_spec hg hy
  obtain ⟨-, x', hk', -, -, -, hbv, hlv⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  have hent : b.cap ∈ f.sig.entryCaps := by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩
  have hfp : Cap.fp ιp F b.cap y := fp_of_region hs hb hk (by
    rw [← eval_params hbv hpar, ← eval_params hlv hpar]; exact hreg)
  refine ⟨hstk b.cap hent y hfp, hio b.cap hent y hfp, fun ⟨r, hr, hm⟩ => ?_⟩
  -- a shared region is the range of a constant-range borrow, which `fieldsOk` keeps off the field
  change r ∈ Sig.sharedRegions f.sig ιp F at hr
  obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
  obtain ⟨hce, hcr⟩ := List.mem_filter.1 hc
  rw [entryCaps_eq hs] at hce
  obtain ⟨g, hgb, rfl⟩ := List.mem_map.1 hce
  obtain ⟨hgg, z, hgk, -, -, -, hzb, hzl⟩ := cap_shape hs hgb
  have hrz : r = BytesCap.region ιp z := by
    simpa [Cap.regions, hgg, hgk, Typed.Constr.eval] using hrc
  subst hrz
  obtain ⟨z0, z1, z2, -⟩ := field_facts hg hgb hgk
  have hq := hfo
  unfold Fn.fieldsOk at hq
  simp only [List.all_eq_true] at hq
  have hq := hq b hb
  rw [hk] at hq
  simp only [List.all_eq_true] at hq
  have hq := hq fl hfl g hgb
  rw [hcr, hgk] at hq
  simp only [Bool.not_true, Bool.false_or] at hq
  have ha := ent_glob hg hq
  simp only [Fn.apart, Fn.fieldAt, Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq,
    IExpr.eval_lit, IExpr.eval_add] at ha
  have hm' : (y - BitVec.ofInt 32 (z.base.eval ι0)).toNat < (z.len.eval ι0).toNat := by
    have := hm
    simp only [BytesCap.region, Region.mem] at this
    rwa [eval_params hzb hpar, eval_params hzl hpar]
  have := mem_int z0 z1 z2 hm'
  omega

/-- **A store into a borrowed range misses every field.** The checker shows that it misses the
    fields of the read-write range it lies in (`storeOk`); a field of another borrow lies in that
    borrow's range, which the read-write one does not meet (`Separated`). -/
theorem store_fields_of_access {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val}
    (h : Holds f ι0 S s ι) {F : TokFp} (hsep : Separated ιp F f.sig.entryCaps)
    (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    {op : StOp} {rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : BorrowAccess f ι (a.add (.lit off.toInt)) op.width true) :
    ∀ j, j < op.width → ¬ f.FieldByte ι0 (ea s rs1 off + BitVec.ofNat 32 j) := by
  intro j hj hy
  have hy := fieldByte_params hs (fun y hy => (h.prot y (param_protected hy)).symm) hy
  have hsep := separated_params hs (fun y hy => (hι y hy).symm) hsep
  obtain ⟨⟨b, hb, x, hk, hm, c1, c2, hfa⟩, _⟩ := hl
  obtain ⟨_, x', hx', _, _, hex, _⟩ := cap_shape hs hb
  rw [hk] at hx'
  cases hx'
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2
  obtain ⟨g0, g1, g2, -⟩ := field_facts h.glob hb hk
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  unfold HasInt at hea
  simp only [IExpr.eval_add, IExpr.eval_lit] at hea
  have hlen := (ea s rs1 off).isLt
  have hw : (ea s rs1 off).toNat = (a.eval ι + off.toInt).toNat := by omega
  have hyn : ((ea s rs1 off + BitVec.ofNat 32 j).toNat : Int) = a.eval ι + off.toInt + j := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨b', hb', x', hk', fl, hfl, i, hi, -, -, -, hyv, hreg'⟩ := fieldByte_spec h.glob hy
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨n', hn', rfl⟩ := List.mem_iff_getElem.1 hb'
  by_cases hnn : n = n'
  · -- the same borrow: the checker showed the store misses its fields
    subst hnn
    rw [hk] at hk'
    cases hk'
    have c3 := hfa rfl rfl fl hfl
    simp only [Fn.apart, Fn.fieldAt, Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq,
      IExpr.eval_lit, IExpr.eval_add] at c3
    omega
  · -- another borrow: the read-write range meets no other
    rw [entryCaps_eq hs] at hsep
    have f1 := fp_of_region (F := F) hs hb hk
      (mem_region (E := a.eval ι + off.toInt) (i := j) g0 (by omega) (by omega) g2 hw)
    have f2 := fp_of_region (F := F) hs hb' hk' hreg'
    have hm := hm rfl
    exact hsep n n' (by simpa using hn) (by simpa using hn') hnn
      (by simp only [List.getElem_map, hex, hm]; rfl) _ (by simpa using f1) (by simpa using f2)

theorem store_fields {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val}
    (h : Holds f ι0 S s ι) {F : TokFp} (hsep : Separated ιp F f.sig.entryCaps)
    (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    {op : StOp} {rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.storeOk S (a.add (.lit off.toInt)) op.width = true) :
    ∀ j, j < op.width → ¬ f.FieldByte ι0 (ea s rs1 off + BitVec.ofNat 32 j) :=
  store_fields_of_access hs h hsep hι ha (storeOk_spec h hl)

/-- **A load at a field reads the field.** When `fieldTy` gives the load at `e` the type `v`, the word
    of 4 bytes at an address of type `e` is `int(v)`. -/
private theorem fieldTy_sound_of_eq {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hkeep : S.fieldsDropped = false) {e : IExpr} {a : Word}
    (ha : HasInt ι a e) {b : Typed.Borrow} (hb : b ∈ f.sig.borrow) {x : Typed.BytesCap}
    (hk : b.cap.kind = .bytes x) {fl : Typed.Field} (hfl : fl ∈ x.fields)
    (hd : (e.eval ι - (Fn.fieldAt x fl).eval ι) % 2 ^ 32 = 0) : HasInt ι (read32 s.mem a) fl.ty := by
  obtain ⟨_, x', hk', _, hf, _, hbv, _⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  have hpar : ∀ y ∈ f.sig.params, ι0 y = ι y := fun y hy => (h.prot y (param_protected hy)).symm
  simp only [Fn.fieldAt, IExpr.eval_add, IExpr.eval_lit] at hd
  have hae : a = fieldAddr ι0 x fl := by
    apply BitVec.eq_of_toNat_eq
    unfold HasInt at ha
    unfold fieldAddr
    rw [BitVec.toNat_ofInt, eval_params hbv hpar]
    have := a.isLt
    omega
  rw [hae]
  exact (h.fields hkeep b hb x hk fl hfl).of_eq (eval_params (hf fl hfl).2 hpar)

theorem fieldTy_sound {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {e v : IExpr} (hv : f.fieldTy S e = some v) {a : Word}
    (ha : HasInt ι a e) : HasInt ι (read32 s.mem a) v := by
  unfold Fn.fieldTy at hv
  split at hv
  · cases hq : S.savedWord with
    | none => simp [hq] at hv
    | some p =>
      simp only [hq, Option.bind_some] at hv
      split at hv
      · rename_i he
        cases hv
        subst e
        obtain ⟨he, hw⟩ := (h.saved p hq).2 ι (fun y hy => (h.prot y (param_protected hy)).symm)
        have hae : a = BitVec.ofInt 32 (p.1.eval ι0) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofInt, he]
          unfold HasInt at ha
          have := a.isLt
          omega
        rw [hae]
        exact hw
      · cases hv
  rename_i hkeep
  have hkeep : S.fieldsDropped = false := by simpa using hkeep
  simp only [Fn.entryFieldTy, hkeep, Bool.false_eq_true, ↓reduceIte] at hv
  obtain ⟨b, hb, hv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨_, x, hk, _, _, _, _, _⟩ := cap_shape hs hb
  rw [hk] at hv
  obtain ⟨fl, hfl, hv⟩ := List.exists_of_findSome?_eq_some hv
  split at hv
  · rename_i heq
    cases hv
    exact fieldTy_sound_of_eq hs h hkeep ha hb hk hfl (h.entEq heq)
  · cases hv

theorem fieldTyFast_sound {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {e v : IExpr} (hv : f.fieldTyFast (f.bounds S) S e = some v) {a : Word}
    (ha : HasInt ι a e) : HasInt ι (read32 s.mem a) v := by
  unfold Fn.fieldTyFast at hv
  split at hv
  · cases hv
  rename_i hkeep
  have hkeep : S.fieldsDropped = false := by simpa using hkeep
  obtain ⟨b, hb, hv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨_, x, hk, _, _, _, _, _⟩ := cap_shape hs hb
  rw [hk] at hv
  obtain ⟨fl, hfl, hv⟩ := List.exists_of_findSome?_eq_some hv
  dsimp only at hv
  split at hv
  · rename_i heq
    cases hv
    apply fieldTy_sound_of_eq hs h hkeep ha hb hk hfl
    simp only [Bool.or_eq_true, beq_iff_eq] at heq
    have hd : e.eval ι = (Fn.fieldAt x fl).eval ι := by
      rcases heq with heq | heq
      · exact IExpr.eval_of_same heq ι
      · have := Interval.interval_sound h.bounds_valid heq
        simp only [IExpr.eval_sub] at this
        omega
    simp [hd]
  · cases hv

/-- Extract a byte or aligned halfword using the machine's little-endian reads. -/
private theorem narrowField_read (m : Word → Byte) (b : Word) {op : LdOp} {i : Nat}
    (hi : i ∈ Fn.fieldLoadOffsets op) :
    (loadVal op m (b + BitVec.ofNat 32 i)).toNat =
      (read32 m b).toNat / 256 ^ i % 256 ^ op.width := by
  have h0 := (m b).isLt
  have h1 := (m (b + 1)).isLt
  have h2 := (m (b + 2)).isLt
  have h3 := (m (b + 3)).isLt
  cases op <;> simp [Fn.fieldLoadOffsets] at hi
  · rcases hi with rfl | rfl | rfl | rfl
    all_goals
      simp [loadVal, read32, readLE, LdOp.width, BitVec.add_assoc, BitVec.toNat_ofNat] <;> omega
  · rcases hi with rfl | rfl
    all_goals
      simp [loadVal, read32, readLE, LdOp.width, BitVec.add_assoc, BitVec.toNat_ofNat] <;> omega

theorem narrowFieldTy_sound {f : Fn} (hs : f.sigOk = true)
    {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    {op : LdOp} {e v : IExpr} (hv : f.narrowFieldTy S op e = some v)
    {a : Word} (ha : HasInt ι a e) : HasInt ι (loadVal op s.mem a) v := by
  unfold Fn.narrowFieldTy at hv
  obtain ⟨i, hi, hv⟩ := List.exists_of_findSome?_eq_some hv
  cases hf : f.fieldTy S (e.sub (.lit i)) with
  | none => simp [hf, litOf] at hv
  | some t =>
    by_cases ht : t.terms = []
    · simp [hf, litOf, ht] at hv
      subst v
      have hd : HasInt ι (a - BitVec.ofNat 32 i) (e.sub (.lit i)) := by
        unfold HasInt at *
        rw [BitVec.toNat_sub, IExpr.eval_sub, IExpr.eval_lit, BitVec.toNat_ofNat]
        omega
      have hw := fieldTy_sound hs h hf hd
      have hc : (read32 s.mem (a - BitVec.ofNat 32 i)).toNat = (t.const % 2 ^ 32).toNat := by
        simp only [HasInt, IExpr.eval, ht, List.map_nil, List.sum_nil, Int.add_zero] at hw
        have := (read32 s.mem (a - BitVec.ofNat 32 i)).isLt
        omega
      have hr := narrowField_read s.mem (a - BitVec.ofNat 32 i) hi
      rw [BitVec.sub_add_cancel, hc] at hr
      simp [HasInt, hr]
    · simp [hf, litOf, ht] at hv

theorem fieldLoadTy_sound {f : Fn} (hs : f.sigOk = true)
    {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    {op : LdOp} {e v : IExpr} (hv : f.fieldLoadTy S op e = some v)
    {a : Word} (ha : HasInt ι a e) : HasInt ι (loadVal op s.mem a) v := by
  unfold Fn.fieldLoadTy at hv
  split at hv
  · rename_i hop
    simp at hop
    subst op
    exact fieldTy_sound hs h hv ha
  · exact narrowFieldTy_sound hs h hv ha

/-- **The fields hold as `Sig.Post` reads them**, under any valuation that agrees with the entry one on
    the parameters: where they lie (`globFacts`) and the word there (`Holds.fields`). -/
theorem Holds.field_holds {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hkeep : S.fieldsDropped = false) {ι' : Val} (hpar : ∀ y ∈ f.sig.params, ι0 y = ι' y) {b : Typed.Borrow}
    (hb : b ∈ f.sig.borrow) {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) {fl : Typed.Field}
    (hfl : fl ∈ x.fields) : Cap.Field.holds ι' s.mem x fl := by
  obtain ⟨-, x', hk', -, hf, -, hbv, hlv⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  have hpar' : ∀ y ∈ f.sig.params, ι y = ι' y := fun y hy => (h.prot y (param_protected hy)).trans (hpar y hy)
  obtain ⟨-, -, -, hff⟩ := field_facts h.glob hb hk
  obtain ⟨w1, w2⟩ := hff fl hfl
  unfold Cap.Field.holds
  simp only [(hf fl hfl).1, Bool.false_eq_true, ↓reduceIte]
  rw [← eval_params hbv hpar', ← eval_params hlv hpar']
  refine ⟨w1, w2, ?_⟩
  have := h.fields hkeep b hb x hk fl hfl
  unfold fieldAddr at this
  rw [eval_params hbv (fun y hy => h.prot y (param_protected hy))]
  exact this.of_eq (eval_params (hf fl hfl).2 hpar)

end NoCompiler.RV32
