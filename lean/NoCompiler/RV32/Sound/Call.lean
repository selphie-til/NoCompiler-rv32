import NoCompiler.RV32.Sound.Rules
import NoCompiler.RV32.Sound.Stack
import NoCompiler.RV32.Sound.Nest
import NoCompiler.RV32.Partial

/-
Calls (unit U9b): what the rule of `Fn.callAfter` gives the proof. The callee's signature has the
shape `calleeSigOk` says, the parameters are instantiated by registers' types, the entry conditions
of the callee hold of the state the call instruction makes, and the type after the call describes
the state the callee returns in.

(Unit U15b) A callee may borrow global variables (`globCap`) that the caller covers (`coversCap`).
Each lies inside a constant-range capability of the caller of the same or a stronger mode, so it is a
shared region of both. (Unit U22a, docs/rv32/u22-callee-cap-design.md (L1)) A callee may also borrow a
range the call lends from an argument borrow of the caller (`lendCap`, `Fn.lendsFrom`): instantiated,
it lies inside that borrow, so off the caller's stack region and the window (`Sig.Pre`), and it misses
the caller's global variables (`Fn.missesGlobs`). `LendCtx.cover` says both; from it the callee's
permission nests in the caller's (`LendCtx.nest`), its precondition holds (its ranges valid and
separated as `Fn.lendOk` decided), the bytes `VerifiedImg.call_widen` newly frees are none the callee
may read, and of the caller's stack region the callee may write only its own (`LendCtx.enter`). The
slots then survive the call as before; a range lent read-write holds what the callee left, which the
type after the call does not record (the checker records nothing of a borrowed range).

(Unit U22b, (L2)) A lent range may have word fields. A parameter of the callee may be the
type of the caller's field at the address of a field of the callee (`Fn.fieldInst`, not trusted:
`Fn.callInst_spec` asks only that every parameter has a value below the fresh variables). The
callee's fields hold on entry because the caller's do at the same addresses with equal types
(`Fn.fieldsLent`, `LendCtx.callee_fields`); retained caller fields hold after the call because the
callee writes none of their bytes (`LendCtx.fields_kept`): its stack, its global variables and the
window miss them (`Fn.FieldsClear`), and a range lent read-write misses them unless the return drops the fields (U127).
This replaces U18a's "a function with fields makes no call".

(Unit U22c, (L3)) At a call (not a tail call) a range may be lent from the caller's stack
(`Fn.lendsStack`): `[sp₀ + c, sp₀ + c + n)`, at or above the sp at the call (`stackRange_sound`, from
what `StackAt` says of sp there). Its bytes are not in a range of the caller, so the callee's permission
nests in the caller's as `Perm.NestAt` says (RV32/Sound/Nest.lean): they are bytes of the caller's stack
region not below any sp the callee may set. They miss the window, the shared bytes and the fields (the
stack region does, `Sig.Pre`, `FieldsClear`) and the callee's own stack region (they are at or above its
top). The fields of a lent range are the caller's slots at the same offsets
(`Fn.stackFieldsLent`). Of the caller's stack region the callee may now write its own stack region and
the ranges lent read-write (`Fn.LentStk`); the slots `afterCall` keeps miss the latter (`Fn.keptSlot`).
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
  /-- (units U15b, U22a) Every borrow is a global variable or a range a caller may lend. -/
  borrow : ∀ b ∈ g.borrow, (∃ x, globCap b = some x) ∨ ∃ x, lendCap b = some x
  take : g.take = []
  give : g.give = []
  inRegs : ∀ p ∈ g.inRegs, p.1 ≠ Reg.ra
  inScoped : ∀ p ∈ g.inRegs, ∀ y ∈ p.2.vars, y ∈ g.params
  preScoped : ∀ y ∈ g.pre.vars, y ∈ g.params
  outScoped : ∀ p ∈ g.outRegs, ∀ y ∈ p.2.vars, y ∈ g.params ∨ y ∈ g.outVars
  postScoped : ∀ y ∈ g.post.vars, y ∈ g.params ∨ y ∈ g.outVars
  outNodup : g.outVars.Nodup
  outApart : ∀ y ∈ g.outVars, y ∉ g.params

theorem calleeSigOk_spec {g : Typed.Sig} (h : calleeSigOk g = true) : CalleeSpec g := by
  unfold calleeSigOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hb, ht, hg, hin, hpre, hout, hpost, hnd, -, hap⟩ := h
  refine ⟨fun b hm => (hb b hm).imp Option.isSome_iff_exists.1 Option.isSome_iff_exists.1, ht, hg,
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

/-! ### Ranges lent to a callee (unit U22a) -/

/-- What `lendCap` says of a borrow: an unguarded byte range, not on the heap, not a constant range,
    with word fields only and no promised exit fields on writable loans. -/
theorem lendCap_spec {b : Typed.Borrow} {x : Typed.BytesCap} (h : lendCap b = some x) :
    b.cap.guard = .tt ∧ b.cap.kind = .bytes x ∧ x.heap = false ∧
      (x.fields = [] ∨ ((x.mode = .ro ∨ b.outFields = []) ∧ ∀ fl ∈ x.fields, fl.byte = false)) ∧
      Cap.constRange b.cap = false := by
  unfold lendCap at h
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨hg, hcr⟩ := hc
  split at h
  case h_2 => cases h
  rename_i y hy
  split at h
  case isFalse => cases h
  rename_i hc2
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at hc2
  exact ⟨hg, hy, hc2.1.1, hc2.2, hcr⟩

/-- A borrow of a callee is an unguarded byte range, not on the heap. -/
theorem callee_shape {g : Typed.Sig} (hok : CalleeSpec g) {b : Typed.Borrow} (hb : b ∈ g.borrow) :
    b.cap.guard = .tt ∧ ∃ x, b.cap.kind = .bytes x ∧ x.heap = false := by
  rcases hok.borrow b hb with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨hg, hk, hh, -⟩ := globCap_spec hx
    exact ⟨hg, x, hk, hh⟩
  · obtain ⟨hg, hk, hh, -⟩ := lendCap_spec hx
    exact ⟨hg, x, hk, hh⟩

theorem callee_entryCaps {g : Typed.Sig} (hok : CalleeSpec g) : g.entryCaps = g.borrow.map (·.cap) := by
  simp [Typed.Sig.entryCaps, hok.take]

/-- The regions of a callee's capability: its range. -/
theorem callee_regions {g : Typed.Sig} (hok : CalleeSpec g) {b : Typed.Borrow} (hb : b ∈ g.borrow)
    {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) (ι : Val) (F : TokFp) :
    Cap.regions ι F b.cap = [BytesCap.region ι x] := by
  obtain ⟨hg, -⟩ := callee_shape hok hb
  simp [Cap.regions, hg, hk, Typed.Constr.eval]

/-- Every byte of a callee's capability that is a constant range (a global variable) is one of its
    shared bytes. -/
theorem callee_fp_sh {g : Typed.Sig} {T : TokEnv} {ιc : Val} {F : TokFp} {s1 : State}
    {c : Typed.Cap} (hc : c ∈ g.entryCaps) (hcr : Cap.constRange c = true) {y : Word}
    (hy : Cap.fp ιc F c y) : ((Sig.spec g T).perm (ιc, F) s1).shMem y := by
  obtain ⟨r, hr, hm⟩ := hy
  exact ⟨r, List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, hcr⟩, hr⟩, hm⟩

/-- What a call reads of the caller's permission `P` (its signature's at the entry state `s0`, under
    the valuation `ιp`): each borrowed range is a range of `P`, writable when read-write, off the stack
    region and the window; each global variable (unit U15b) is a shared region; and (unit U22a)
    every shared byte is in a global variable. -/
structure CallerPerm (f : Fn) (P : Perm) (ιp : Val) (s0 : State) : Prop where
  caps : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x →
    BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr) ∧
      ∀ y, (BytesCap.region ιp x).mem y →
        ¬ (Spec.stackRegion s0 f.sig.stack).mem y ∧ ¬ ioMem y
  globs : ∀ b ∈ f.sig.borrow, ∀ x, globCap b = some x → BytesCap.region ιp x ∈ P.sh
  sh : ∀ y, P.shMem y → ∃ b ∈ f.sig.borrow, Cap.constRange b.cap = true ∧
    ∃ z, b.cap.kind = .bytes z ∧ (BytesCap.region ιp z).mem y

/-- The permission of a function's signature at its entry is what a call reads of it. -/
theorem callerPerm_of_pre {f : Fn} (hs : f.sigOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : State} (hpre : Sig.Pre f.sig T ιp F s0) :
    CallerPerm f ((Sig.spec f.sig T).perm (ιp, F) s0) ιp s0 := by
  refine ⟨fun b hb x hk => ?_, fun b hb x hx => ?_, fun y ⟨r, hr, hm⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := perm_caps hs T ιp F s0 b hb x hk
    have hc : b.cap ∈ f.sig.entryCaps := by
      rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩
    exact ⟨h1, h2, fun y hy =>
      ⟨hpre.2.2.2.2.1 b.cap hc y (fp_of_region hs hb hk hy),
        hpre.2.2.2.2.2.2.1 b.cap hc y (fp_of_region hs hb hk hy)⟩⟩
  · obtain ⟨-, hk, -, -, -, -, -, -, -, hcr⟩ := globCap_spec hx
    show _ ∈ Sig.sharedRegions f.sig ιp F
    exact List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2
      ⟨by rw [entryCaps_eq hs]; exact List.mem_map.2 ⟨b, hb, rfl⟩, hcr⟩,
      by simp [Cap.regions, (globCap_spec hx).1, hk, Typed.Constr.eval]⟩
  · change r ∈ Sig.sharedRegions f.sig ιp F at hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
    obtain ⟨hc, hcr⟩ := List.mem_filter.1 hc
    rw [entryCaps_eq hs] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hg, z, hk, -⟩ := cap_shape hs hb
    refine ⟨b, hb, hcr, z, hk, ?_⟩
    have : Cap.regions ιp F b.cap = [BytesCap.region ιp z] := by
      simp [Cap.regions, hg, hk, Typed.Constr.eval]
    rw [this, List.mem_singleton] at hrc
    exact hrc ▸ hm

/-- (unit U22b) Where `fieldTy` finds a type: at the address of a field of this function, whose
    type it is. -/
theorem fieldTy_spec {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {e v : IExpr} (hv : f.entryFieldTy S e = some v) {a : Word}
    (ha : HasInt ι a e) : ∃ b ∈ f.sig.borrow, ∃ x, b.cap.kind = .bytes x ∧ ∃ fl ∈ x.fields,
      a = fieldAddr ι0 x fl ∧ v = fl.ty := by
  unfold Fn.entryFieldTy at hv
  split at hv
  · cases hv
  obtain ⟨b, hb, hv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨-, x, hk, -, -, -, hbv, -⟩ := cap_shape hs hb
  rw [hk] at hv
  simp only at hv
  obtain ⟨fl, hfl, hv⟩ := List.exists_of_findSome?_eq_some hv
  split at hv
  · rename_i heq
    cases hv
    have hpar : ∀ y ∈ f.sig.params, ι0 y = ι y := fun y hy => (h.prot y (param_protected hy)).symm
    have hd := h.entEq heq
    simp only [Fn.fieldAt, IExpr.eval_add, IExpr.eval_lit] at hd
    refine ⟨b, hb, x, hk, fl, hfl, ?_, rfl⟩
    apply BitVec.eq_of_toNat_eq
    unfold HasInt at ha
    unfold fieldAddr
    rw [BitVec.toNat_ofInt, eval_params hbv hpar]
    have := a.isLt
    omega
  · cases hv

/-- (unit U22b) The type `fieldTy` finds is a field's, over this function's parameters. -/
theorem fieldTy_vars {f : Fn} (hs : f.sigOk = true) {S : Ty} {e v : IExpr}
    (hv : f.entryFieldTy S e = some v) : ∀ y ∈ v.vars, y ∈ f.sig.params := by
  unfold Fn.entryFieldTy at hv
  split at hv
  · cases hv
  obtain ⟨b, hb, hv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨-, x, hk, -, hf, -⟩ := cap_shape hs hb
  rw [hk] at hv
  simp only at hv
  obtain ⟨fl, hfl, hv⟩ := List.exists_of_findSome?_eq_some hv
  split at hv
  · cases hv
    exact (hf fl hfl).2
  · cases hv

/-- (unit U22c) What a call that may lend the stack knows of the stack: the entry sp's variable is the
    entry sp, a multiple of 16 and at least `stack`; and `e`, the sp at the call, is `sp₀ + d` for the
    offset `d` of sp's type (`offOf`) when `-stack ≤ d ≤ 0`. -/
def StackAt (f : Fn) (S : Ty) (ι : Val) (s0 : State) (e : Nat) : Prop :=
  ∃ x, f.spVar = some x ∧ ι x = (s0.reg Reg.sp).toNat ∧ (s0.reg Reg.sp).toNat % 16 = 0 ∧
    f.sig.stack ≤ (s0.reg Reg.sp).toNat ∧
    ∀ d, (S.reg Reg.sp).bind f.offOf = some d → -(f.sig.stack : Int) ≤ d → d ≤ 0 → (e : Int) = ι x + d

theorem stackRegion_base {s : State} {n : Nat} (h : n ≤ (s.reg Reg.sp).toNat) :
    (Spec.stackRegion s n).base.toNat = (s.reg Reg.sp).toNat - n := by
  have := (s.reg Reg.sp).isLt
  simp only [Spec.stackRegion]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stackGlobalFacts_holds {f : Fn} {P : Perm} {ι ιp : Val} {s0 : State}
    (hcp : CallerPerm f P ιp s0)
    (hsp : ∀ v, f.spVar = some v → ι v = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat) :
    ∀ ψ ∈ f.stackGlobalFacts, ψ.holds ι := by
  intro ψ hψ
  unfold Fn.stackGlobalFacts at hψ
  split at hψ
  case h_2 => simp at hψ
  rename_i v hv
  split at hψ
  · simp at hψ
  rename_i hn
  obtain ⟨b, hb, hm⟩ := List.mem_filterMap.1 hψ
  cases hg : globCap b with
  | none => simp [hg] at hm
  | some x =>
    simp only [hg, Option.map_some, Option.some.injEq] at hm
    subst ψ
    obtain ⟨-, hk, -, -, hbt, hlt, hbase, hlen, hend, -⟩ := globCap_spec hg
    have eb : ∀ ρ, x.base.eval ρ = x.base.const := by intro ρ; simp [IExpr.eval, hbt]
    have el : ∀ ρ, x.len.eval ρ = x.len.const := by intro ρ; simp [IExpr.eval, hlt]
    have hs := hsp v hv
    have hu := (s0.reg Reg.sp).isLt
    simp only [Fn.apart, Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
      IExpr.eval_var, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hleft : ι v ≤ x.base.const
    · exact Or.inl (by omega)
    by_cases hright : x.base.const + x.len.const ≤ ι v - f.sig.stack
    · exact Or.inr (by omega)
    exfalso
    let k : Int := max (ι v - f.sig.stack) x.base.const
    have hk0 : 0 ≤ k := by omega
    have hk32 : k < 2 ^ 32 := by omega
    let w : Word := BitVec.ofInt 32 k
    have hw : (w.toNat : Int) = k := by
      rw [BitVec.toNat_ofInt]
      omega
    have hbStack := stackRegion_base hstk
    have hsStack : (Spec.stackRegion s0 f.sig.stack).size = f.sig.stack := rfl
    have hwStack : (Spec.stackRegion s0 f.sig.stack).mem w := by
      rw [Region.mem_iff (by rw [hbStack, hsStack]; omega), hbStack, hsStack]
      omega
    have hbGlobal : ((BytesCap.region ιp x).base.toNat : Int) = x.base.const := by
      change ((BitVec.ofInt 32 (x.base.eval ιp)).toNat : Int) = _
      rw [eb, BitVec.toNat_ofInt]
      omega
    have hsGlobal : ((BytesCap.region ιp x).size : Int) = x.len.const := by
      change ((x.len.eval ιp).toNat : Int) = _
      rw [el]
      omega
    have hwGlobal : (BytesCap.region ιp x).mem w := by
      rw [Region.mem_iff (by omega)]
      omega
    exact ((hcp.caps b hb x hk).2.2 w hwGlobal).1 hwStack

/-- (unit U22c) What `stackRange` checked: `B` is `sp₀ + c`, `L` the number `n`, and sp at the point
    is `sp₀ + d` with `-stack ≤ d ≤ c`, `0 ≤ n` and `c + n ≤ 0`. -/
theorem stackRange_spec {f : Fn} {S : Ty} {B L : IExpr} {c n : Int}
    (h : f.stackRange S B L = some (c, n)) :
    f.offOf B = some c ∧ L.terms = [] ∧ L.const = n ∧ ∃ d, (S.reg Reg.sp).bind f.offOf = some d ∧
      -(f.sig.stack : Int) ≤ d ∧ d ≤ c ∧ 0 ≤ n ∧ c + n ≤ 0 := by
  unfold Fn.stackRange at h
  split at h
  · rename_i c' d' hc hd
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcond
      exact ⟨hc, h1, rfl, d', hd, h2, h3, h4, h5⟩
    · cases h
  · cases h

/-- (unit U22c) **A range lent from the stack** (`stackRange`), where `StackAt` holds: `[sp₀ + c,
    sp₀ + c + n)`, in the address space, each byte in the stack region and at or above the sp at the
    call. -/
theorem stackRange_sound {f : Fn} {S : Ty} {ι : Val} {s0 : State} {e : Nat} (hA : StackAt f S ι s0 e)
    {B L : IExpr} {c n : Int} (h : f.stackRange S B L = some (c, n)) :
    ∃ x, f.spVar = some x ∧ ι x = (s0.reg Reg.sp).toNat ∧ (s0.reg Reg.sp).toNat % 16 = 0 ∧
      B.eval ι = ι x + c ∧ L.eval ι = n ∧ 0 ≤ B.eval ι ∧ 0 ≤ L.eval ι ∧ B.eval ι + L.eval ι ≤ 2 ^ 32 ∧
      ∀ w : Word, B.eval ι ≤ w.toNat → (w.toNat : Int) < B.eval ι + L.eval ι →
        (Spec.stackRegion s0 f.sig.stack).mem w ∧ e ≤ w.toNat := by
  obtain ⟨hoff, hL, hn, d, hd, h1, h2, h3, h4⟩ := stackRange_spec h
  obtain ⟨x, hx, hι, hal, hstk, hat⟩ := hA
  obtain ⟨x', hx', hB⟩ := offOf_sound hoff ι
  rw [hx] at hx'
  cases hx'
  have hLe : L.eval ι = n := by simp [IExpr.eval, hL, hn]
  have he := hat d hd h1 (by omega)
  have hlt := (s0.reg Reg.sp).isLt
  refine ⟨x, hx, hι, hal, hB, hLe, by omega, by omega, by omega, fun w hw1 hw2 => ⟨?_, by omega⟩⟩
  have hb := stackRegion_base (s := s0) (n := f.sig.stack) hstk
  have hsz : (Spec.stackRegion s0 f.sig.stack).size = f.sig.stack := rfl
  rw [Region.mem_iff (by rw [hb, hsz]; omega), hb, hsz]
  omega

/-- (unit U22c) `y` is a byte of a range the call lends `g` read-write from the stack (`stackRange`). -/
def Fn.LentStk (f : Fn) (S : Ty) (θ : Subst) (g : Typed.Sig) (ι : Val) (y : Word) : Prop :=
  ∃ b ∈ g.borrow, ∃ x, lendCap b = some x ∧ x.mode = .rw ∧ ∃ c n,
    f.stackRange S (x.base.subst θ) (x.len.subst θ) = some (c, n) ∧ ∃ v, f.spVar = some v ∧
      ι v + c ≤ y.toNat ∧ (y.toNat : Int) < ι v + c + n

/-- (unit U22a) The context of a call or tail call at a point of type `S` that holds under `ι`: the
    caller's parameters are as the valuation `ιp` of its signature has them, its permission `P` is
    what `CallerPerm` says, the callee `g` has the shape of `calleeSigOk`, and the call lends it what
    `lendOk` says under θ, the instantiation of its parameters. The callee's valuation is
    `IExpr.upd ι θ`. (Unit U22c) `stk` is true at a call, which may lend the stack; `e` is the sp
    there, and `StackAt` holds. -/
structure LendCtx (f : Fn) (S : Ty) (θ : Subst) (g : Typed.Sig) (ι ιp : Val) (P : Perm)
    (s0 : State) (stk : Bool) (e : Nat) : Prop where
  sig : f.sigOk = true
  callee : CalleeSpec g
  lend : f.lendOk S θ g stk = true
  ent : ∀ ψ, f.ent S ψ = true → ψ.holds ι
  glob : ∀ p ∈ f.globFacts, p.holds ι
  params : ∀ y ∈ f.sig.params, ι y = ιp y
  perm : CallerPerm f P ιp s0
  stack : stk = true → StackAt f S ι s0 e

theorem Holds.lendCtx {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    (hs : f.sigOk = true) {θ : Subst} {g : Typed.Sig} (hok : CalleeSpec g) {stk : Bool} {e : Nat}
    (hlend : f.lendOk S θ g stk = true) {ιp : Val} (hι : ∀ y ∈ f.sig.params, ι y = ιp y) {P : Perm}
    {s0 : State} (hcp : CallerPerm f P ιp s0) (hst : stk = true → StackAt f S ι s0 e) :
    LendCtx f S θ g ι ιp P s0 stk e :=
  ⟨hs, hok, hlend, fun _ he => h.ent he, h.glob, hι, hcp, hst⟩

namespace LendCtx
variable {f : Fn} {S : Ty} {θ : Subst} {g : Typed.Sig} {ι ιp : Val} {P : Perm} {s0 : State}
  {stk : Bool} {e : Nat}

/-- A borrowed range of the caller is in the address space (its `capFactsOf`). -/
theorem capFacts (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow} (hb : b ∈ f.sig.borrow)
    {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) :
    x.base.eval ι = x.base.eval ιp ∧ x.len.eval ι = x.len.eval ιp ∧
      0 ≤ x.base.eval ιp ∧ 0 ≤ x.len.eval ιp ∧ x.base.eval ιp + x.len.eval ιp ≤ 2 ^ 32 := by
  obtain ⟨-, x', hk', -, -, -, hbv, hlv⟩ := cap_shape C.sig hb
  rw [hk] at hk'
  cases hk'
  have eb : x.base.eval ι = x.base.eval ιp := eval_params hbv C.params
  have el : x.len.eval ι = x.len.eval ιp := eval_params hlv C.params
  obtain ⟨g1, g2, g3, -⟩ := field_facts C.glob hb hk
  exact ⟨eb, el, by omega, by omega, by omega⟩

theorem stackArgFacts_holds (C : LendCtx f S θ g ι ιp P s0 stk e)
    (hsp : ∀ v, f.spVar = some v → ι v = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat) :
    ∀ ψ ∈ f.stackArgFacts, ψ.holds ι := by
  intro ψ hψ
  unfold Fn.stackArgFacts at hψ
  split at hψ
  case h_1 => simp at hψ
  rename_i v hv
  split at hψ
  · simp at hψ
  rename_i hn
  obtain ⟨b, hb, hm⟩ := List.mem_filterMap.1 hψ
  cases hg : lendCap b with
  | none => simp [hg] at hm
  | some x =>
    simp only [hg, Option.bind_some] at hm
    split at hm
    case isFalse => cases hm
    rename_i hlen
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hlen
    cases hm
    have hk := (lendCap_spec hg).2.1
    obtain ⟨eb, el, hbase, _, hend⟩ := C.capFacts hb hk
    have hpos : 0 < x.len.eval ιp := by simpa [IExpr.eval, hlen.1] using hlen.2
    have hs := hsp v hv
    have hu := (s0.reg Reg.sp).isLt
    simp only [Fn.apart, Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
      IExpr.eval_var, Bool.or_eq_true, decide_eq_true_eq]
    rw [eb, el]
    by_cases hleft : ι v ≤ (x.base.eval ιp)
    · exact Or.inl (by omega)
    by_cases hright : (x.base.eval ιp) + (x.len.eval ιp) ≤ ι v - f.sig.stack
    · exact Or.inr (by omega)
    exfalso
    let k : Int := max (ι v - f.sig.stack) (x.base.eval ιp)
    have hk0 : 0 ≤ k := by omega
    have hk32 : k < 2 ^ 32 := by omega
    let w : Word := BitVec.ofInt 32 k
    have hw : (w.toNat : Int) = k := by
      rw [BitVec.toNat_ofInt]
      omega
    have hbStack := stackRegion_base hstk
    have hsStack : (Spec.stackRegion s0 f.sig.stack).size = f.sig.stack := rfl
    have hwStack : (Spec.stackRegion s0 f.sig.stack).mem w := by
      rw [Region.mem_iff (by rw [hbStack, hsStack]; omega), hbStack, hsStack]
      omega
    have hbGlobal : ((BytesCap.region ιp x).base.toNat : Int) = (x.base.eval ιp) := by
      change ((BitVec.ofInt 32 (x.base.eval ιp)).toNat : Int) = _
      rw [BitVec.toNat_ofInt]
      omega
    have hsGlobal : ((BytesCap.region ιp x).size : Int) = (x.len.eval ιp) := by
      change ((x.len.eval ιp).toNat : Int) = _
      omega
    have hwGlobal : (BytesCap.region ιp x).mem w := by
      rw [Region.mem_iff (by omega)]
      omega
    exact ((C.perm.caps b hb x hk).2.2 w hwGlobal).1 hwStack

/-- A range `[B, B + L)` that `lendsFrom` lends from the caller's borrow `b'`: in the address space,
    inside `b'`'s range, which is an argument borrow (not a constant range), read-write if asked. -/
theorem lendsFrom_sound (C : LendCtx f S θ g ι ιp P s0 stk e) {B L : IExpr} {rw : Bool}
    {b' : Typed.Borrow} (hb' : b' ∈ f.sig.borrow) (hl : f.lendsFrom S B L rw b' = true) :
    ∃ y, b'.cap.kind = .bytes y ∧ (rw = true → y.mode = .rw) ∧
      0 ≤ B.eval ι ∧ 0 ≤ L.eval ι ∧ B.eval ι + L.eval ι ≤ 2 ^ 32 ∧
      (Region.mk (BitVec.ofInt 32 (B.eval ι)) (L.eval ι).toNat).within (BytesCap.region ιp y) := by
  unfold Fn.lendsFrom at hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨-, hl⟩ := hl
  cases hk : b'.cap.kind with
  | token _ => rw [hk] at hl; cases hl
  | bytes y =>
    rw [hk] at hl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
    obtain ⟨⟨⟨hm, h1⟩, h2⟩, h3⟩ := hl
    have c1 := C.ent _ h1
    have c2 := C.ent _ h2
    have c3 := C.ent _ h3
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2 c3
    obtain ⟨eb, el, g1, g2, g3⟩ := C.capFacts hb' hk
    refine ⟨y, rfl, fun hr => ?_, by omega, c2, by omega, ?_⟩
    · rcases hm with hm | hm
      · exact hm
      · rw [hr] at hm; cases hm
    · unfold Region.within BytesCap.region
      simp only
      rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      omega

/-- A range that `missesGlobs` accepts holds no shared byte of the caller. -/
theorem misses (C : LendCtx f S θ g ι ιp P s0 stk e) {B L : IExpr} (hm : f.missesGlobs S B L = true)
    {w : Word} (hw : B.eval ι ≤ w.toNat ∧ (w.toNat : Int) < B.eval ι + L.eval ι) : ¬ P.shMem w := by
  intro hsh
  obtain ⟨g', hg', hcr, z, hz, hmz⟩ := C.perm.sh w hsh
  unfold Fn.missesGlobs at hm
  have h1 := List.all_eq_true.1 hm g' hg'
  rw [hcr, hz] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  have c := C.ent _ h1
  simp only [Fn.apart, Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add,
    Bool.or_eq_true] at c
  obtain ⟨eb, el, g1, g2, g3⟩ := C.capFacts hg' hz
  have := mem_int g1 g2 g3 hmz
  omega

/-- A borrow `lendCap` accepts is not a global variable. -/
theorem globCap_none {b : Typed.Borrow} {x : Typed.BytesCap} (h : lendCap b = some x) :
    globCap b = none := by
  cases hg : globCap b with
  | none => rfl
  | some y =>
    have h2 := (lendCap_spec h).2.2.2.2
    rw [(globCap_spec hg).2.2.2.2.2.2.2.2.2] at h2
    cases h2

/-- What `lendOk` asks of a range `lendCap` accepts: lent from an argument borrow (unit U22a, U22b),
    or (unit U22c), at a call, from the stack. -/
theorem lent_cases (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow} (hb : b ∈ g.borrow)
    {x : Typed.BytesCap} (hlc : lendCap b = some x) :
    ((f.sig.borrow.any (f.lendsFrom S (x.base.subst θ) (x.len.subst θ) (x.mode == .rw)) &&
        f.missesGlobs S (x.base.subst θ) (x.len.subst θ) &&
        (x.mode == .ro || f.missesFields S (x.base.subst θ) (x.len.subst θ) || f.callDrops S θ g) &&
        f.fieldsLent S θ x) = true) ∨
    (stk = true ∧ ∃ c n, f.stackRange S (x.base.subst θ) (x.len.subst θ) = some (c, n) ∧
      f.stackFieldsLent S θ x c n = true) := by
  have hl := C.lend
  unfold Fn.lendOk at hl
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  have hb1 := hl.1 b hb
  rw [globCap_none hlc, hlc] at hb1
  simp only [Bool.or_eq_true] at hb1
  rcases hb1 with h | h
  · exact .inl (by simpa only [Bool.and_eq_true] using h)
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hs, h⟩ := h
    unfold Fn.lendsStack at h
    split at h
    · rename_i c n hr
      exact .inr ⟨hs, c, n, hr, h⟩
    · cases h

/-- A range the call lends from an argument borrow (unit U22a): in the address space under the
    callee's valuation, inside an argument borrow `b'` of the caller (read-write if the range is), and
    off the caller's shared bytes. -/
theorem lent (C : LendCtx f S θ g ι ιp P s0 stk e) {x : Typed.BytesCap}
    (harg : (f.sig.borrow.any (f.lendsFrom S (x.base.subst θ) (x.len.subst θ) (x.mode == .rw)) &&
        f.missesGlobs S (x.base.subst θ) (x.len.subst θ) &&
        (x.mode == .ro || f.missesFields S (x.base.subst θ) (x.len.subst θ) || f.callDrops S θ g) &&
        f.fieldsLent S θ x) = true) :
    ∃ b' ∈ f.sig.borrow, ∃ y, b'.cap.kind = .bytes y ∧ (x.mode = .rw → y.mode = .rw) ∧
      0 ≤ x.base.eval (IExpr.upd ι θ) ∧ 0 ≤ x.len.eval (IExpr.upd ι θ) ∧
      x.base.eval (IExpr.upd ι θ) + x.len.eval (IExpr.upd ι θ) ≤ 2 ^ 32 ∧
      (BytesCap.region (IExpr.upd ι θ) x).within (BytesCap.region ιp y) ∧
      ∀ w : Word, x.base.eval (IExpr.upd ι θ) ≤ w.toNat →
        (w.toNat : Int) < x.base.eval (IExpr.upd ι θ) + x.len.eval (IExpr.upd ι θ) → ¬ P.shMem w := by
  simp only [Bool.and_eq_true, List.any_eq_true] at harg
  obtain ⟨⟨⟨⟨b', hb', hfrom⟩, hmiss⟩, -⟩, -⟩ := harg
  obtain ⟨y, hky, hmode, v1, v2, v3, hw⟩ := C.lendsFrom_sound hb' hfrom
  simp only [IExpr.eval_subst] at v1 v2 v3 hw
  refine ⟨b', hb', y, hky, fun hr => hmode (by simp [hr]), v1, v2, v3, hw, fun w h1 h2 => ?_⟩
  exact C.misses hmiss (by simp only [IExpr.eval_subst]; exact ⟨h1, h2⟩)

/-- A global variable of the callee (unit U15b): covered by one of the caller's. -/
theorem globl (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow} (hb : b ∈ g.borrow)
    {x : Typed.BytesCap} (hgc : globCap b = some x) :
    ∃ b' ∈ f.sig.borrow, coversCap b' b = true := by
  have hl := C.lend
  unfold Fn.lendOk at hl
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  have hb1 := hl.1 b hb
  rw [hgc] at hb1
  simpa using hb1

/-- A capability of the callee is valid: its range lies in the address space. -/
theorem valid (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow} (hb : b ∈ g.borrow)
    {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) :
    0 ≤ x.base.eval (IExpr.upd ι θ) ∧ 0 ≤ x.len.eval (IExpr.upd ι θ) ∧
      x.base.eval (IExpr.upd ι θ) + x.len.eval (IExpr.upd ι θ) ≤ 2 ^ 32 := by
  rcases C.callee.borrow b hb with ⟨x', hx⟩ | ⟨x', hx⟩
  · obtain ⟨-, hk', -, -, hbt, hlt, h0, h1, h2, -⟩ := globCap_spec hx
    rw [hk] at hk'
    cases hk'
    simp only [IExpr.eval, hbt, hlt, List.map_nil, List.sum_nil, Int.add_zero]
    omega
  · obtain ⟨-, hk', -⟩ := lendCap_spec hx
    rw [hk] at hk'
    cases hk'
    rcases C.lent_cases hb hx with harg | ⟨hs, c, n, hr, -⟩
    · obtain ⟨-, -, -, -, -, v1, v2, v3, -⟩ := C.lent harg
      exact ⟨v1, v2, v3⟩
    · obtain ⟨-, -, -, -, -, -, v1, v2, v3, -⟩ := stackRange_sound (C.stack hs) hr
      simp only [IExpr.eval_subst] at v1 v2 v3
      exact ⟨v1, v2, v3⟩

/-- **The ranges of the callee lie in the caller's.** A global variable inside the caller's that
    covers it, a shared region; (unit U22a) a lent range inside the argument borrow it is lent from,
    off the caller's shared bytes, stack region and the window; or (unit U22c) a range lent from the
    stack: each byte in the caller's stack region at or above the sp at the call, and a byte of a range
    lent read-write from the stack (`Fn.LentStk`) when the callee may write it. -/
theorem cover (C : LendCtx f S θ g ι ιp P s0 stk e) {F : TokFp} {c : Typed.Cap} (hc : c ∈ g.entryCaps)
    {r : Region} (hr : r ∈ Cap.regions (IExpr.upd ι θ) F c) :
    (∃ r' ∈ P.rd ++ P.wr, r.within r' ∧ (c.exclusive = true → r' ∈ P.wr) ∧
      (Cap.constRange c = true → r' ∈ P.sh) ∧
      (Cap.constRange c = false → ∀ y, r.mem y →
        ¬ P.shMem y ∧ ¬ (Spec.stackRegion s0 f.sig.stack).mem y ∧ ¬ ioMem y)) ∨
    (Cap.constRange c = false ∧ ∀ y, r.mem y → (Spec.stackRegion s0 f.sig.stack).mem y ∧
      e ≤ y.toNat ∧ (c.exclusive = true → f.LentStk S θ g ι y)) := by
  rw [callee_entryCaps C.callee] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  rcases C.callee.borrow b hb with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨b', hb', hcv⟩ := C.globl hb hx
    obtain ⟨x', x2, hx', hx2, hm, hw⟩ := coversCap_spec hcv
    rw [hx] at hx2
    cases hx2
    obtain ⟨-, hk, -, -, -, -, -, -, -, hcr⟩ := globCap_spec hx
    obtain ⟨-, hk', -⟩ := globCap_spec hx'
    rw [callee_regions C.callee hb hk, List.mem_singleton] at hr
    subst hr
    obtain ⟨h1, h2, -⟩ := C.perm.caps b' hb' x' hk'
    refine .inl ⟨_, h1, hw _ ιp, fun he => h2 (hm ?_), fun _ => C.perm.globs b' hb' x' hx',
      fun h => absurd h (by simp [hcr])⟩
    simp only [Typed.Cap.exclusive, hk, beq_iff_eq] at he
    exact he
  · obtain ⟨-, hk, -, -, hcr⟩ := lendCap_spec hx
    rw [callee_regions C.callee hb hk, List.mem_singleton] at hr
    subst hr
    rcases C.lent_cases hb hx with harg | ⟨hs, c, n, hrg, -⟩
    · obtain ⟨b', hb', y, hky, hmode, v1, v2, v3, hw, hsh⟩ := C.lent harg
      obtain ⟨h1, h2, h3⟩ := C.perm.caps b' hb' y hky
      refine .inl ⟨_, h1, hw, fun he => h2 (hmode ?_), fun h => absurd h (by simp [hcr]),
        fun _ w hm => ?_⟩
      · simp only [Typed.Cap.exclusive, hk, beq_iff_eq] at he
        exact he
      · have hi := mem_int v1 v2 v3 hm
        exact ⟨hsh w hi.1 hi.2, h3 w (Region.mem_of_within hm hw)⟩
    · obtain ⟨v, hv, -, -, hB, hL, v1, v2, v3, hw⟩ := stackRange_sound (C.stack hs) hrg
      simp only [IExpr.eval_subst] at hB hL v1 v2 v3 hw
      refine .inr ⟨hcr, fun w hm => ?_⟩
      have hi := mem_int v1 v2 v3 hm
      obtain ⟨h1, h2⟩ := hw w hi.1 hi.2
      refine ⟨h1, h2, fun he => ⟨b, hb, x, hx, ?_, c, n, hrg, v, hv, by omega, by omega⟩⟩
      simpa only [Typed.Cap.exclusive, hk, beq_iff_eq] using he

/-- A byte of a range of the callee's permission: one of its shared bytes (a global variable), or
    (unit U22a) a lent byte, off the caller's shared bytes, stack region and the window. -/
theorem range_cases (C : LendCtx f S θ g ι ιp P s0 stk e) {T : TokEnv} {F : TokFp} {s1 : State} {y : Word}
    (hy : ∃ r ∈ ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).rd ++
      ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).wr, r.mem y) :
    ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).shMem y ∨
      (¬ P.shMem y ∧ ¬ (Spec.stackRegion s0 f.sig.stack).mem y ∧ ¬ ioMem y) ∨
      ((Spec.stackRegion s0 f.sig.stack).mem y ∧ e ≤ y.toNat) := by
  obtain ⟨r, hr, hm⟩ := hy
  have hr' : r ∈ Sig.readRegions g (IExpr.upd ι θ) F ++ Sig.writeRegions g (IExpr.upd ι θ) F := hr
  simp only [Sig.readRegions, Sig.writeRegions, List.mem_append, List.mem_flatMap,
    List.mem_filter] at hr'
  obtain ⟨c, hc, hrc⟩ : ∃ c ∈ g.entryCaps, r ∈ Cap.regions (IExpr.upd ι θ) F c := by
    rcases hr' with ⟨c, ⟨hc, -⟩, hrc⟩ | ⟨c, ⟨hc, -⟩, hrc⟩ <;> exact ⟨c, hc, hrc⟩
  cases hcr : Cap.constRange c with
  | true => exact .inl (callee_fp_sh hc hcr ⟨r, hrc, hm⟩)
  | false =>
    rcases C.cover hc hrc with ⟨-, -, -, -, -, h⟩ | ⟨-, h⟩
    · exact .inr (.inl (h hcr y hm))
    · obtain ⟨h1, h2, -⟩ := h y hm
      exact .inr (.inr ⟨h1, h2⟩)

/-- Covered globals inherit the caller's entry separation from the stack and the I/O window. -/
theorem glob_off_stack (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow}
    (hb : b ∈ g.borrow) {x : Typed.BytesCap} (hx : globCap b = some x)
    {F : TokFp} {w : Word} (hfp : Cap.fp (IExpr.upd ι θ) F b.cap w) :
    ¬ (Spec.stackRegion s0 f.sig.stack).mem w ∧ ¬ ioMem w := by
  obtain ⟨b', hb', hcv⟩ := C.globl hb hx
  obtain ⟨x', x2, hx', hx2, -, hw⟩ := coversCap_spec hcv
  rw [hx] at hx2
  cases hx2
  obtain ⟨-, hk, -⟩ := globCap_spec hx
  obtain ⟨-, hk', -⟩ := globCap_spec hx'
  obtain ⟨r, hr, hm⟩ := hfp
  rw [callee_regions C.callee hb hk, List.mem_singleton] at hr
  subst hr
  exact (C.perm.caps b' hb' x' hk').2.2 w (Region.mem_of_within hm (hw _ ιp))

/-- The footprint of a live stack borrow lies inside the caller's stack. -/
theorem stackBorrow_mem (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow}
    (hb : b ∈ g.borrow) (hs : f.stackBorrow S θ stk b = true)
    {F : TokFp} {w : Word} (hfp : Cap.fp (IExpr.upd ι θ) F b.cap w) :
    (Spec.stackRegion s0 f.sig.stack).mem w := by
  unfold Fn.stackBorrow at hs
  split at hs
  · rename_i x hx
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp hs
    cases he : f.stackRange S (x.base.subst θ) (x.len.subst θ) with
    | none => simp [he] at hr
    | some p =>
      obtain ⟨c, n⟩ := p
      obtain ⟨-, hk, -⟩ := lendCap_spec hx
      obtain ⟨r, hm, hw⟩ := hfp
      rw [callee_regions C.callee hb hk, List.mem_singleton] at hm
      subst hm
      obtain ⟨-, -, -, -, -, -, v1, v2, v3, hmem⟩ := stackRange_sound (C.stack hs) he
      simp only [IExpr.eval_subst] at v1 v2 v3 hmem
      obtain ⟨lo, hi⟩ := mem_int v1 v2 v3 hw
      exact (hmem w lo hi).1
  · cases hs

/-- A successfully lent range outside the stack case comes from the caller's
    entry capabilities. Their footprints cannot overlap its stack. -/
theorem nonstack_off_stack (C : LendCtx f S θ g ι ιp P s0 stk e) {b : Typed.Borrow}
    (hb : b ∈ g.borrow) (hs : f.stackBorrow S θ stk b = false)
    {F : TokFp} {w : Word} (hfp : Cap.fp (IExpr.upd ι θ) F b.cap w) :
    ¬ (Spec.stackRegion s0 f.sig.stack).mem w := by
  rcases C.callee.borrow b hb with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact (C.glob_off_stack hb hx hfp).1
  rcases C.lent_cases hb hx with harg | ⟨hst, c, n, hr, -⟩
  · obtain ⟨b', hb', y, hky, -, -, -, -, hw, -⟩ := C.lent harg
    obtain ⟨-, hk, -⟩ := lendCap_spec hx
    obtain ⟨r, hm, hmem⟩ := hfp
    rw [callee_regions C.callee hb hk, List.mem_singleton] at hm
    subst hm
    exact ((C.perm.caps b' hb' y hky).2.2 w (Region.mem_of_within hmem hw)).1
  · simp [Fn.stackBorrow, hx, hst, hr] at hs

theorem lendSep_pairwise {S : Ty} {θ : Subst} {stk : Bool} : ∀ {bs : List Typed.Borrow}, f.lendSep S θ stk bs = true →
    bs.Pairwise fun b b' => f.lendApart S θ stk b b' = true
  | [], _ => List.Pairwise.nil
  | b :: bs, h => by
    simp only [Fn.lendSep, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (lendSep_pairwise h.2)

/-- Two borrows of the callee that `lendApart` lets be lent together, one of them exclusive, have no
    byte in common. -/
theorem apart_sound (C : LendCtx f S θ g ι ιp P s0 stk e) {F : TokFp} {b b' : Typed.Borrow}
    (hb : b ∈ g.borrow) (hb' : b' ∈ g.borrow) (hap : f.lendApart S θ stk b b' = true)
    (hex : b.cap.exclusive = true ∨ b'.cap.exclusive = true) {w : Word}
    (h1 : Cap.fp (IExpr.upd ι θ) F b.cap w) (h2 : Cap.fp (IExpr.upd ι θ) F b'.cap w) : False := by
  obtain ⟨-, x, hk, -⟩ := callee_shape C.callee hb
  obtain ⟨-, y, hk', -⟩ := callee_shape C.callee hb'
  obtain ⟨r1, hr1, hm1⟩ := h1
  obtain ⟨r2, hr2, hm2⟩ := h2
  rw [callee_regions C.callee hb hk, List.mem_singleton] at hr1
  rw [callee_regions C.callee hb' hk', List.mem_singleton] at hr2
  subst hr1 hr2
  obtain ⟨a1, a2, a3⟩ := C.valid hb hk
  obtain ⟨b1, b2, b3⟩ := C.valid hb' hk'
  have m1 := mem_int a1 a2 a3 hm1
  have m2 := mem_int b1 b2 b3 hm2
  have hrw : x.mode = .rw ∨ y.mode = .rw := by
    simp only [Typed.Cap.exclusive, hk, hk', beq_iff_eq] at hex
    exact hex
  unfold Fn.lendApart at hap
  split at hap
  · rename_i x' y' hx hy
    obtain ⟨-, hkx, -, -, hbx, hlx, -⟩ := globCap_spec hx
    obtain ⟨-, hky, -, -, hby, hly, -⟩ := globCap_spec hy
    rw [hk] at hkx
    rw [hk'] at hky
    cases hkx
    cases hky
    unfold globApart at hap
    rw [hx, hy] at hap
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hap
    simp only [IExpr.eval, hbx, hlx, hby, hly, List.map_nil, List.sum_nil, Int.add_zero] at m1 m2
    rcases hap with (⟨h, h'⟩ | h) | h
    · rcases hrw with e | e
      · rw [e] at h; cases h
      · rw [e] at h'; cases h'
    · omega
    · omega
  · rw [hk, hk'] at hap
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at hap
    have fp1 : Cap.fp (IExpr.upd ι θ) F b.cap w :=
      ⟨_, by rw [callee_regions C.callee hb hk]; exact List.mem_singleton_self _, hm1⟩
    have fp2 : Cap.fp (IExpr.upd ι θ) F b'.cap w :=
      ⟨_, by rw [callee_regions C.callee hb' hk']; exact List.mem_singleton_self _, hm2⟩
    rcases hap with ⟨hg, hs⟩ | ⟨hg, hs⟩ | ⟨h, h'⟩ | h
    · exact C.nonstack_off_stack hb (by simpa using hg) fp1 (C.stackBorrow_mem hb' hs fp2)
    · exact C.nonstack_off_stack hb' (by simpa using hg) fp2 (C.stackBorrow_mem hb hs fp1)
    · rcases hrw with e | e
      · rw [e] at h; cases h
      · rw [e] at h'; cases h'
    · have c := C.ent _ h
      simp only [Fn.apart, Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add,
        IExpr.eval_subst, Bool.or_eq_true] at c
      omega

/-- The callee's capabilities may be lent together (`Separated`): `lendSep` decided it. -/
theorem sep (C : LendCtx f S θ g ι ιp P s0 stk e) (F : TokFp) : Separated (IExpr.upd ι θ) F g.entryCaps := by
  have he := callee_entryCaps C.callee
  have hl := C.lend
  unfold Fn.lendOk at hl
  simp only [Bool.and_eq_true] at hl
  have hpw := List.pairwise_iff_getElem.1 (lendSep_pairwise hl.2)
  intro i j hi hj hij hex y hyi hyj
  have hi' : i < g.borrow.length := by rw [he] at hi; simpa using hi
  have hj' : j < g.borrow.length := by rw [he] at hj; simpa using hj
  have ei : g.entryCaps[i] = g.borrow[i].cap := by simp [he]
  have ej : g.entryCaps[j] = g.borrow[j].cap := by simp [he]
  rw [ei] at hex hyi
  rw [ej] at hyj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact C.apart_sound (List.getElem_mem hi') (List.getElem_mem hj') (hpw i j hi' hj' h)
      (.inl hex) hyi hyj
  · exact C.apart_sound (List.getElem_mem hj') (List.getElem_mem hi') (hpw j i hj' hi' h)
      (.inr hex) hyj hyi

/-- (unit U22b) What `lendOk` asks of a range lent from an argument borrow: it misses this function's
    field words when it is read-write and the return keeps them (`missesFields`), and its fields are this function's
    (`fieldsLent`). -/
theorem lent_fields {x : Typed.BytesCap}
    (harg : (f.sig.borrow.any (f.lendsFrom S (x.base.subst θ) (x.len.subst θ) (x.mode == .rw)) &&
        f.missesGlobs S (x.base.subst θ) (x.len.subst θ) &&
        (x.mode == .ro || f.missesFields S (x.base.subst θ) (x.len.subst θ) || f.callDrops S θ g) &&
        f.fieldsLent S θ x) = true) :
    (f.callDrops S θ g = false → x.mode = .rw → f.missesFields S (x.base.subst θ) (x.len.subst θ) = true) ∧
      f.fieldsLent S θ x = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at harg
  obtain ⟨⟨-, hmf⟩, hfl⟩ := harg
  refine ⟨fun hkeep hr => ?_, hfl⟩
  rcases hmf with (hm | hm) | hd
  · rw [hr] at hm; cases hm
  · exact hm
  · simp [hd] at hkeep

/-- (unit U22b) **The fields of the callee's ranges hold** in a memory `m` where this function's do:
    a global variable has none, and each field of a lent range lies inside it, is 4-aligned, and is
    a field of this function at the same address whose type is equal modulo 2^32 (`fieldsLent`); or
    (unit U22c), for a range lent from the stack, a slot of this function at the same offset, whose word
    `m` holds (`hsl`, `stackFieldsLent`). -/
theorem callee_fields (C : LendCtx f S θ g ι ιp P s0 stk e) {ι0 : Val} {s : State}
    (h : Holds f ι0 S s ι) {m : Word → Byte} (hfm : ∀ y, f.FieldByte ι0 y → m y = s.mem y)
    (hsl : ∀ p ∈ S.slots, ∀ v, f.spVar = some v →
      HasInt ι (read32 m (BitVec.ofInt 32 (ι v + p.1))) p.2) {b : Typed.Borrow}
    (hb : b ∈ g.borrow) {x : Typed.BytesCap} (hk : b.cap.kind = .bytes x) :
    ∀ fl ∈ x.fields, Cap.Field.holds (IExpr.upd ι θ) m x fl := by
  intro fl hfl
  rcases C.callee.borrow b hb with ⟨x', hx⟩ | ⟨x', hx⟩
  · obtain ⟨-, hk', -, hf, -⟩ := globCap_spec hx
    rw [hk] at hk'
    cases hk'
    rw [hf] at hfl
    cases hfl
  · obtain ⟨-, hk', -⟩ := lendCap_spec hx
    rw [hk] at hk'
    cases hk'
    rcases C.lent_cases hb hx with harg | ⟨hs, c, n, hrg, hsf⟩
    case inr =>
      -- (unit U22c) lent from the stack: the field is the slot at `c + off`
      have hq := List.all_eq_true.1 hsf fl hfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq
      obtain ⟨⟨⟨hby, e1⟩, e2⟩, e3⟩ := hq
      split at e3
      case h_2 => cases e3
      rename_i w hw
      obtain ⟨v, hv, hιv, hal, hB, hL, -⟩ := stackRange_sound (C.stack hs) hrg
      simp only [IExpr.eval_subst] at hB hL
      have hrd := hsl _ (Typed.lookup_mem hw) v hv
      have he := h.entEq e3
      unfold Cap.Field.holds
      simp only [hby, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      have ha : x.base.eval (IExpr.upd ι θ) + fl.off = ι v + (c + fl.off) := by omega
      rw [ha]
      unfold HasInt at hrd ⊢
      rw [IExpr.eval_subst] at he
      simp only at hrd
      omega
    have hq := List.all_eq_true.1 (lent_fields harg).2 fl hfl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨⟨⟨hby, e1⟩, e2⟩, e3⟩ := hq
    split at e3
    case h_2 => cases e3
    rename_i v hv
    have c1 := C.ent _ e1
    have c2 := C.ent _ e2
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add,
      IExpr.eval_subst] at c1 c2
    unfold Cap.Field.holds
    simp only [hby, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, c2, ?_⟩
    have ha : HasInt ι (BitVec.ofInt 32 (x.base.eval (IExpr.upd ι θ) + fl.off))
        ((x.base.subst θ).add (.lit fl.off)) := by
      unfold HasInt
      simp only [IExpr.eval_add, IExpr.eval_lit, IExpr.eval_subst]
      rw [BitVec.toNat_ofInt]
      omega
    have hw := fieldTy_sound C.sig h hv ha
    have haddr : ∀ i, i < 4 → f.FieldByte ι0
        (BitVec.ofInt 32 (x.base.eval (IExpr.upd ι θ) + fl.off) + BitVec.ofNat 32 i) := by
      intro i hi
      unfold Fn.fieldTy at hv
      split at hv
      · cases hq : S.savedWord with
        | none => simp [hq] at hv
        | some p =>
          simp only [hq, Option.bind_some] at hv
          split at hv
          · rename_i he
            have hp := (h.saved p hq).2 ι (fun z hz => (h.prot z (param_protected hz)).symm)
            have hb := (h.saved p hq).1 i hi
            rw [hp.1, ← he, IExpr.eval_add, IExpr.eval_lit, IExpr.eval_subst] at hb
            exact hb
          · cases hv
      · obtain ⟨b', hb', y, hky, fl', hfl', hae, _⟩ := fieldTy_spec C.sig h hv ha
        exact ⟨b', hb', y, hky, fl', hfl', i, hi, by rw [hae]⟩
    have hm : read32 m (BitVec.ofInt 32 (x.base.eval (IExpr.upd ι θ) + fl.off)) =
        read32 s.mem (BitVec.ofInt 32 (x.base.eval (IExpr.upd ι θ) + fl.off)) := by
      unfold read32
      congr 1
      exact readLE_congr _ _ 4 _ (fun i hi => hfm _ (haddr i hi))
    rw [hm]
    have he := h.entEq e3
    unfold HasInt at hw ⊢
    rw [IExpr.eval_subst] at he
    omega

/-- (unit U22b) **The callee writes no field of this function.** A byte of a field is off the stack
    region, the window and the shared bytes (`FieldsClear`), so off the callee's stack, which lies in
    this function's, and off its global variables, which are shared bytes of this function; and a
    range lent read-write misses it (`missesFields`). -/
theorem fields_kept (C : LendCtx f S θ g ι ιp P s0 stk e) {ι0 : Val}
    (hkeep : f.callDrops S θ g = false)
    (hpar0 : ∀ y ∈ f.sig.params, ι0 y = ι y) {T : TokEnv} {F : TokFp} {s1 : State}
    (hN : ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).NestAt P)
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack) (hfc : f.FieldsClear ι0 s0 P) :
    ∀ y, f.FieldByte ι0 y → ¬ ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).writable y := by
  intro y hy hw
  obtain ⟨hstk, hio, hsh⟩ := hfc y hy
  rcases hw with ⟨r, hr, hm⟩ | hw | hw | hw
  · have hr' : r ∈ Sig.writeRegions g (IExpr.upd ι θ) F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    obtain ⟨hc, hex⟩ := List.mem_filter.1 hc
    cases hcr : Cap.constRange c with
    | true => exact hsh (hN.sh y (callee_fp_sh (T := T) (s1 := s1) hc hcr ⟨r, hrc, hm⟩))
    | false =>
      rw [callee_entryCaps C.callee] at hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      rcases C.callee.borrow b hb with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [(globCap_spec hx).2.2.2.2.2.2.2.2.2] at hcr
        cases hcr
      · obtain ⟨-, hk, -⟩ := lendCap_spec hx
        rw [callee_regions C.callee hb hk, List.mem_singleton] at hrc
        subst hrc
        have hrw : x.mode = .rw := by
          simpa only [Typed.Cap.exclusive, hk, beq_iff_eq] using hex
        obtain ⟨a1, a2, a3⟩ := C.valid hb hk
        have hi := mem_int a1 a2 a3 hm
        rcases C.lent_cases hb hx with harg | ⟨hs, c, n, hrg, -⟩
        case inr =>
          -- (unit U22c) lent from the stack: a field byte is off the stack region
          obtain ⟨-, -, -, -, -, -, -, -, -, hw⟩ := stackRange_sound (C.stack hs) hrg
          simp only [IExpr.eval_subst] at hw
          exact hstk (hw y hi.1 hi.2).1
        have hmf := (lent_fields harg).1 hkeep hrw
        obtain ⟨b', hb', y', hky, fl, hfl, i, hi4, -, -, -, hyv, -⟩ :=
          fieldByte_spec C.glob (fieldByte_params C.sig hpar0 hy)
        unfold Fn.missesFields at hmf
        have hq := List.all_eq_true.1 hmf b' hb'
        rw [hky] at hq
        have c := C.ent _ (List.all_eq_true.1 hq fl hfl)
        simp only [Fn.apart, Fn.fieldAt, Constr.holds, Constr.eval, decide_eq_true_eq,
          IExpr.eval_add, IExpr.eval_lit, IExpr.eval_subst, Bool.or_eq_true] at c
        omega
  · exact hstk (hstkP ▸ hN.stk.stk_mem (Pg := Perm.stkPart _) hw)
  · exact hio hw
  · exact hsh (hN.sh y hw)

end LendCtx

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

/-- The values `instBy` gives: every parameter one, each satisfying what `v`'s values do. -/
theorem instBy_spec {v : Var → Option IExpr} {Q : IExpr → Prop} (hv : ∀ y e, v y = some e → Q e) :
    ∀ {ys : List Var} {θ : Subst}, instBy v ys = some θ →
    (∀ p ∈ θ, p.1 ∈ ys ∧ Q p.2) ∧ ∀ y ∈ ys, ∃ e, θ.lookup y = some e
  | [], θ, h => by
    simp only [instBy, Option.some.injEq] at h
    subst h
    simp
  | y :: ys, θ, h => by
    simp only [instBy] at h
    cases hc : v y with
    | none => rw [hc] at h; cases h
    | some e =>
      rw [hc] at h
      cases hr : instBy v ys with
      | none => rw [hr] at h; cases h
      | some θ' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := instBy_spec hv hr
        refine ⟨fun p hp => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨List.mem_cons_self .., hv _ _ hc⟩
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

/-- An expression whose variables are below `n > 0` has its largest variable below `n`. -/
theorem maxVar_lt {e : IExpr} {n : Nat} (h0 : 0 < n) (h : ∀ y ∈ e.vars, y < n) : e.maxVar < n := by
  obtain ⟨c, ts⟩ := e
  simp only [IExpr.maxVar, IExpr.vars] at h ⊢
  induction ts with
  | nil => simpa using h0
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.foldr_cons]
    exact Nat.max_lt.2 ⟨h.1, ih h.2⟩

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

/-- The shared ROM case checks the link PC explicitly because the two domains can intersect. -/
private theorem callDomOk_sound {f : Fn} {k len : Nat} {t : Word} {Dg : Dom}
    (h : f.callDomOk k t Dg = true) (hlen : len = 2 ∨ len = 4)
    (hdom : f.dom.mem (f.pcOf (k + len / 2))) : ¬ Dg.mem (f.pcOf (k + len / 2)) := by
  unfold Fn.callDomOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨_, hlink2⟩, hlink4⟩
  · exact Dom.apart_spec h _ hdom
  · rcases hlen with rfl | rfl
    · exact hlink2
    · exact hlink4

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

/-- The instantiation of a callee's parameters (`Fn.callInst`): every parameter a value, each
    below the fresh variables of the point: a register's type mentions variables of `S`, (unit U22b)
    a field's type parameters of this function. -/
theorem Fn.callInst_spec {f : Fn} (hs : f.sigOk = true) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    {S : Ty} {g : Typed.Sig} {θ : Subst} (h : f.callInst S g = some θ) :
    (∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar < f.freshAt S) ∧ ∀ y ∈ g.params, ∃ e, θ.lookup y = some e := by
  unfold Fn.callInst at h
  refine instBy_spec (Q := fun e => e.maxVar < f.freshAt S) (fun y e hv => ?_) h
  split at hv
  · rename_i e' he'
    cases hv
    exact Nat.lt_of_le_of_lt (callInst0_maxVar he') (f.freshAt_gt S)
  · unfold Fn.fieldInst at hv
    obtain ⟨b, -, hv⟩ := List.exists_of_findSome?_eq_some hv
    split at hv
    · obtain ⟨fl, -, hv⟩ := List.exists_of_findSome?_eq_some hv
      split at hv
      · split at hv
        · rename_i v hv'
          cases hv
          have hfa := f.freshAt_ge S
          refine maxVar_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (f.freshAt_gt S)) (fun z hz => ?_)
          exact Nat.lt_of_lt_of_le (hpf z (param_protected (fieldTy_vars hs hv' z hz))) hfa
        · -- (unit U22c) a slot's type
          unfold Fn.slotTy at hv
          obtain ⟨c, -, hv⟩ := Option.bind_eq_some_iff.1 hv
          exact Nat.lt_of_le_of_lt (Ty.le_maxVar_slot (Typed.lookup_mem hv)) (f.freshAt_gt S)
      · cases hv
    · cases hv

/-- **After a call.** The callee returned in `s2`: the registers it keeps are as they were, its
    `out` registers and exit constraint are as its signature says (under a valuation `ιg'` that
    agrees with the instantiation off the `out` variables), and the words of the slots are
    unchanged. Then the type `afterCall` makes describes `s2` under the valuation that gives the
    renamed `out` variables the callee's values. -/
theorem afterCall_holds {forget : Bool} {f : Fn} {ι0 : Val} {S : Ty} {s s2 : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) {g : Typed.Sig} (hok : CalleeSpec g) {θ : Subst}
    (hθ1 : ∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar < f.freshAt S)
    (hθ2 : ∀ y ∈ g.params, ∃ e, θ.lookup y = some e) {ιg' : Val}
    (hag : ∀ y, y ∉ g.outVars → ιg' y = IExpr.upd ι θ y)
    (hregs : Sig.RegsHave ιg' s2 g.outRegs) (hpost : g.post.holds ιg')
    (hkept : ∀ r ∈ preservedRegs, s2.reg r = s.reg r)
    (hslots : ∀ p ∈ S.slots, f.keptSlot S θ g p = true → ∀ x, f.spVar = some x →
      read32 s2.mem (BitVec.ofInt 32 (ι x + p.1)) = read32 s.mem (BitVec.ofInt 32 (ι x + p.1)))
    (hfl : (S.fieldsDropped || forget) = false → f.FieldsHold ι0 s2.mem) :
    Holds f ι0 (f.afterCall S g θ forget) s2 (setFrom ι (f.freshAt S) (g.outVars.map ιg')) := by
  have hx : S.maxVar < (f.freshAt S : Nat) := f.freshAt_gt S
  have hθ1' : ∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ f.freshAt S - 1 :=
    fun p hp => ⟨(hθ1 p hp).1, Nat.le_sub_one_of_lt (hθ1 p hp).2⟩
  have hx' : f.freshAt S - 1 < f.freshAt S := Nat.sub_one_lt (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hx))
  have hxf : f.fresh ≤ (f.freshAt S : Nat) := f.freshAt_ge S
  have hbelow : ∀ y : Nat, y < (f.freshAt S : Nat) → setFrom ι (f.freshAt S) (g.outVars.map ιg') y = ι y :=
    fun y hy => setFrom_below hy
  have hsp : s2.reg Reg.sp = s.reg Reg.sp := hkept _ (by decide)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun y hy => ?_, fun p hp y hy => ?_,
    fun y hy => ?_, fun p hp y hy => ?_, hfl, fun _ hp => nomatch hp⟩
  · simp only [Fn.afterCall, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨hp, hpr⟩
    · exact (hregs q hq).of_eq (eval_rename hok hθ1' hθ2 hx' hag (hok.outScoped q hq)).symm
    · have hr : preservedRegs.contains p.1 = true := hpr
      have hr' : p.1 ∈ preservedRegs := List.contains_iff_mem.1 hr
      rw [hkept _ hr']
      exact (h.regs p hp).of_eq (IExpr.eval_congr_max (fun z hz => by
        have := Ty.le_maxVar_reg hp
        exact (hbelow z (by omega)).symm))
  · simp only [Fn.afterCall, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact holds_rename hok hθ1' hθ2 hx' hag (fun y hy => hok.postScoped y hy) hpost
    · exact (Typed.Constr.holds_congr (fun z hz => by
        have := Ty.le_maxVar_fact hp
        exact (hbelow z (by omega)))).2 (h.facts p hp)
  · exact (holds_congr_vars (fun y hy => (hbelow y (Nat.lt_of_lt_of_le (hpf y (hgv p hp y hy)) hxf)).symm)).1
      (h.glob p hp)
  · rw [hbelow y (Nat.lt_of_lt_of_le (hpf y hy) hxf)]
    exact h.prot y hy
  · simp only [Fn.afterCall, List.mem_filter] at hp
    obtain ⟨hp', hkp⟩ := hp
    obtain ⟨r1, r2, r3⟩ := h.slots p hp' y hy
    have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hslots p hp' hkp y hy]
    exact ⟨r1, r2, r3.of_eq (IExpr.eval_congr_max (fun z hz => by
      have := Ty.le_maxVar_slot hp'
      exact (hbelow z (by omega)).symm))⟩
  · have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hsp]
    exact h.spLe y hy
  · simp only [Fn.afterCall, List.mem_filter] at hp
    have hy' : y < (f.freshAt S : Nat) := Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf
    rw [hbelow y hy', hsp]
    exact h.slotsAbove p hp.1 y hy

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

theorem Holds.callPre {f : Fn} {S : Ty} {ι0 ι : Val} {s : State} (h : Holds f ι0 S s ι)
    (hs : ∀ p ∈ f.spFacts, p.holds ι) (hg : ∀ p ∈ f.stackGlobalFacts, p.holds ι)
    (ha : ∀ p ∈ f.stackArgFacts, p.holds ι)
    {p : Constr} (hp : f.callPre S p = true) : p.holds ι := by
  rcases Bool.or_eq_true_iff.mp hp with hsmall | hfull
  · have hpart := (Bool.and_eq_true_iff.mp hsmall).2
    clear hp hsmall
    induction p with
    | and a b ha hb =>
      rw [Fn.smallPre, Bool.and_eq_true] at hpart
      exact Bool.and_eq_true_iff.mpr ⟨ha hpart.1, hb hpart.2⟩
    | _ =>
      simp only [Fn.smallPre, Bool.or_eq_true] at hpart
      rcases hpart with hsp | hr
      · exact (h.addFacts hs).ent hsp
      · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hr
        exact (h.addFacts (ps := f.spFacts ++ [r]) (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hs x hx
          · rw [List.mem_singleton.mp hx]; exact (List.mem_append.mp hr).elim (hg r) (ha r))).ent he
  · exact (h.addFacts (ps := f.spFacts ++ f.stackGlobalFacts) (by
      intro x hx
      exact (List.mem_append.mp hx).elim (hs x) (hg x))).ent hfull

/-! ### The callee is entered, and the caller's permission holds its run -/

/-- **The callee's permission nests in the caller's** (units U15b, U22a, U22c): its stack region lies
    inside the caller's (`hstk`, from `nest_call`), each of its ranges inside a range of the caller or
    (unit U22c) in the caller's stack region at or above the sp at the call, `e`, which is the top of
    the callee's stack region (`LendCtx.cover`), and its shared bytes, its global variables, are the
    caller's. -/
theorem LendCtx.nest {f : Fn} {S : Ty} {θ : Subst} {g : Typed.Sig} {ι ιp : Val} {P : Perm}
    {s0 : State} {stk : Bool} {e : Nat} (C : LendCtx f S θ g ι ιp P s0 stk e) {T : TokEnv} {F : TokFp}
    {s1 : State} (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack) (he : e = (s1.reg Reg.sp).toNat)
    (hstk : Perm.Nest { rd := [], wr := [], stk := Spec.stackRegion s1 g.stack } P) :
    ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).NestAt P := by
  have htop : ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).top = s1.reg Reg.sp := Spec.top_of_stk rfl
  have hup : ∀ y, (Spec.stackRegion s0 f.sig.stack).mem y → e ≤ y.toNat →
      P.stk.mem y ∧ ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).top.toNat ≤ y.toNat :=
    fun y h1 h2 => ⟨hstkP ▸ h1, by rw [htop, ← he]; exact h2⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_, hstk.gStk, hstk.pStk, hstk.lo, hstk.hi, fun y hy => ?_⟩
  · have hr' : r ∈ Sig.readRegions g (IExpr.upd ι θ) F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    rcases C.cover (List.mem_filter.1 hc).1 hrc with ⟨r', h1, h2, -⟩ | ⟨-, h⟩
    · exact .inl ⟨r', h1, h2⟩
    · exact .inr fun y hy => hup y (h y hy).1 (h y hy).2.1
  · have hr' : r ∈ Sig.writeRegions g (IExpr.upd ι θ) F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    rcases C.cover (List.mem_filter.1 hc).1 hrc with ⟨r', -, h2, h3, -⟩ | ⟨-, h⟩
    · exact .inl ⟨r', h3 (List.mem_filter.1 hc).2, h2⟩
    · exact .inr fun y hy => hup y (h y hy).1 (h y hy).2.1
  · obtain ⟨r, hr, hm⟩ := hy
    have hr' : r ∈ Sig.sharedRegions g (IExpr.upd ι θ) F := hr
    obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
    rcases C.cover (List.mem_filter.1 hc).1 hrc with ⟨r', -, h2, -, h4, -⟩ | ⟨h, -⟩
    · exact ⟨r', h4 (List.mem_filter.1 hc).2, Region.mem_of_within hm h2⟩
    · rw [(List.mem_filter.1 hc).2] at h; cases h

/-- **The callee is entered** (units U9b, U15b, U22a). At a call or tail call whose callee's `in`
    registers and entry constraint hold as the rule checked and whose stack region lies inside the
    caller's (`hstk`): the callee's permission nests in the caller's; its precondition holds (its
    ranges are valid and separated as `lendOk` decided, and miss its stack region and the window,
    being the caller's shared bytes or lent from the caller's borrows, which miss both, or (unit
    U22c) lent from the caller's stack at or above the sp, which is off the window and above the
    callee's stack region); it reads no byte that the caller's shared regions add
    (`VerifiedImg.call_widen`: its global variables are shared bytes of its own, its lent ranges miss
    the caller's); and of the caller's stack region it may write only its own stack region and (unit
    U22c) the ranges lent to it read-write from the stack (`Fn.LentStk`). -/
theorem LendCtx.enter {f : Fn} {S : Ty} {θ : Subst} {g : Typed.Sig} {ι ιp : Val} {P : Perm}
    {s0 : State} {stk : Bool} {e : Nat} (C : LendCtx f S θ g ι ιp P s0 stk e) {T : TokEnv} {F : TokFp}
    {s1 : State} (he : e = (s1.reg Reg.sp).toNat)
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hstkio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x)
    (hstksh : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ P.shMem x)
    (hshio : ∀ x, P.shMem x → ¬ ioMem x)
    (hstk : Perm.Nest { rd := [], wr := [], stk := Spec.stackRegion s1 g.stack } P)
    (hin : Sig.RegsHave (IExpr.upd ι θ) s1 g.inRegs) (hpre : g.pre.holds (IExpr.upd ι θ))
    (hn : g.stack ≤ (s1.reg Reg.sp).toNat)
    (hfl : ∀ b ∈ g.borrow, ∀ x, b.cap.kind = .bytes x → ∀ fl ∈ x.fields,
      Cap.Field.holds (IExpr.upd ι θ) s1.mem x fl) :
    ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).NestAt P ∧ (Sig.spec g T).pre (IExpr.upd ι θ, F) s1 ∧
      (∀ x, ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).New P.sh x →
        (¬ ∃ r ∈ ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).rd ++
          ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).wr, r.mem x) ∧
        ¬ ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).stk.mem x ∧ ¬ ioMem x) ∧
      (∀ x, (Spec.stackRegion s0 f.sig.stack).mem x →
        ((Sig.spec g T).perm (IExpr.upd ι θ, F) s1).writable x →
        (Spec.stackRegion s1 g.stack).mem x ∨ f.LentStk S θ g ι x) := by
  have hN := C.nest (T := T) (F := F) hstkP he hstk
  have hin0 : ∀ x, (Spec.stackRegion s1 g.stack).mem x → (Spec.stackRegion s0 f.sig.stack).mem x :=
    fun x hm => hstkP ▸ hN.stk.stk_mem (Pg := Perm.stkPart _) hm
  -- (unit U22c) a byte at or above the callee's sp is not in its stack region
  have habove : ∀ x : Word, e ≤ x.toNat → ¬ (Spec.stackRegion s1 g.stack).mem x := fun x hx hm => by
    have hb := stackRegion_base (s := s1) (n := g.stack) hn
    have hsz' : (Spec.stackRegion s1 g.stack).size = g.stack := rfl
    have := (s1.reg Reg.sp).isLt
    rw [Region.mem_iff (by rw [hsz', hb]; omega), hsz', hb] at hm
    omega
  refine ⟨hN, ?_, fun x hx => ⟨fun hr => ?_, fun hm => hstksh x (hin0 x hm) hx.1, hshio x hx.1⟩,
    fun x hx hw => ?_⟩
  · show Sig.Pre g T (IExpr.upd ι θ) F s1
    have hfp : ∀ c ∈ g.entryCaps, ∀ x, Cap.fp (IExpr.upd ι θ) F c x →
        ¬ (Spec.stackRegion s1 g.stack).mem x ∧ ¬ ioMem x := by
      intro c hc x ⟨r, hrc, hm⟩
      cases hcr : Cap.constRange c with
      | true =>
        rw [callee_entryCaps C.callee] at hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
        rcases C.callee.borrow b hb with ⟨z, hz⟩ | ⟨z, hz⟩
        · obtain ⟨hoff, hio⟩ := C.glob_off_stack hb hz ⟨r, hrc, hm⟩
          exact ⟨fun hm' => hoff (hin0 x hm'), hio⟩
        · rw [(lendCap_spec hz).2.2.2.2] at hcr
          cases hcr
      | false =>
        rcases C.cover hc hrc with ⟨-, -, -, -, -, h⟩ | ⟨-, h⟩
        · obtain ⟨-, h2, h3⟩ := h hcr x hm
          exact ⟨fun hm' => h2 (hin0 x hm'), h3⟩
        · obtain ⟨h1, h2, -⟩ := h x hm
          exact ⟨habove x h2, hstkio x h1⟩
    refine ⟨hin, hpre, fun c hc => ?_, C.sep F, fun c hc x hx => (hfp c hc x hx).1, hn,
      fun c hc x hx => (hfp c hc x hx).2, fun x hm => hstkio x (hin0 x hm)⟩
    rw [callee_entryCaps C.callee] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hg, x, hk, hh⟩ := callee_shape C.callee hb
    rw [cap_valid_bytes hg hk hh]
    exact ⟨C.valid hb hk, hfl b hb x hk⟩
  · rcases C.range_cases hr with h | h | h
    · exact hx.2 h
    · exact h.1 hx.1
    · exact hstksh x h.1 hx.1
  · rcases hw with ⟨r, hr, hm⟩ | hw | hw | hw
    · have hr' : r ∈ Sig.writeRegions g (IExpr.upd ι θ) F := hr
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr'
      rcases C.cover (List.mem_filter.1 hc).1 hrc with ⟨r', -, h2, -, h4, h5⟩ | ⟨-, h⟩
      · cases hcr : Cap.constRange c with
        | true =>
          exact absurd (hN.sh x (callee_fp_sh (T := T) (s1 := s1) (List.mem_filter.1 hc).1 hcr
            ⟨r, hrc, hm⟩)) (hstksh x hx)
        | false => exact absurd hx (h5 hcr x hm).2.1
      · exact .inr ((h x hm).2.2 (List.mem_filter.1 hc).2)
    · exact .inl hw
    · exact absurd hw (hstkio x hx)
    · exact absurd (hN.sh x hw) (hstksh x hx)

/-- The callee's stack region misses the peripheral window when the caller's does: it lies inside
    it (`Perm.Nest`). -/
theorem callee_io {Pg P : Perm} {s0 : State} {sf : Nat} (hN : Pg.Nest P)
    (hP : P.stk = Spec.stackRegion s0 sf) (hio : ∀ x, (Spec.stackRegion s0 sf).mem x → ¬ ioMem x) :
    ∀ x, Pg.stk.mem x → ¬ ioMem x := fun x hx => hio x (hP ▸ hN.stk_mem hx)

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
    is one of this function's and outside `D`: the run then leaves `D` at a stop of this function.
    (Unit U23c) The call steps, and from the callee's entry the run, stated by `R` (`Runs`: it ends,
    or every prefix), goes on as the callee allows (`CalleeRuns`). -/
theorem call_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {F : TokFp} {ι0 : Val} {S S' : Ty}
    {s s0 : State} {ι : Val} {P : Perm} {k : Nat} {d : Decoded}
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hstkio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x)
    (hstksh : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ P.shMem x)
    (hshio : ∀ x, P.shMem x → ¬ ioMem x) {ιp : Val} (hs : f.sigOk = true)
    (hcp : CallerPerm f P ιp s0) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) (hev : f.entry.toNat % 2 = 0)
    (hfc : f.FieldsClear ι0 s0 P)
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) (hf : c.fetch s.pc = some d)
    (hlen : d.len = 2 ∨ d.len = 4) (hd : InD D s)
    (hdom : f.dom.mem (f.pcOf (k + d.len / 2)))
    {R : (State → Prop) → State → Prop} (hR : Runs c P D R)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, CalleeRuns R P Dg t (Sig.spec g T) Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (hc : d.instr.effect = Effect.call) (hs : f.callAfter k S d.instr = some S') :
    InD D s ∧ (∃ s', Step c P s s') ∧ ∀ s', Step c P s s' →
      R (fun s2 => Lands f ι0 ι s2 [(k + d.len / 2, S')] ∨ (¬ InD D s2 ∧ s2.pc ∈ f.stops)) s' := by
  unfold Fn.callAfter at hs
  rcases hT : f.callTarget k S d.instr with _ | t
  · rw [hT] at hs; cases hs
  rw [hT] at hs
  dsimp only at hs
  rcases hL : f.callees.lookup t with _ | ⟨g, Dg⟩
  · rw [hL] at hs; cases hs
  rw [hL] at hs
  dsimp only at hs
  split at hs
  · cases hs
  rcases hI : f.callInst S g with _ | θ
  · rw [hI] at hs; cases hs
  rw [hI] at hs
  dsimp only at hs
  split at hs
  case isFalse => cases hs
  rename_i hcond
  simp only [Option.some.injEq] at hs
  subst hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨hsig, hcov⟩, ht⟩, hcallDom⟩, hinr⟩, hpre⟩, hstkok⟩ := hcond
  have hok := calleeSigOk_spec hsig
  obtain ⟨hθ1, hθ2⟩ := Fn.callInst_spec hs hpf hI
  obtain ⟨⟨Sg, hrun, hSg⟩, -⟩ := hcalls t g Dg hL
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
  have hnd : ¬ Dg.mem (f.pcOf (k + d.len / 2)) := callDomOk_sound hcallDom hlen hdom
  refine ⟨hd, ⟨s1, .exec hf hin1 hex hspok
    (Perm.Havoc.refl _ _ _)⟩, fun s1' hst' => ?_⟩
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
  have hn : g.stack ≤ (s1'.reg Reg.sp).toNat := by rw [hsp1]; omega
  have hentry : Entry Dg t s1' :=
    ⟨hpc1, by rw [hra1]; exact hnd, by rw [hra1]; exact Fn.pcOf_aligned hev _,
      by rw [hsp1]; unfold aligned; exact cs3⟩
  -- the callee's permission nests in the caller's, its precondition holds (unit U22b: the fields of
  -- what it is lent hold, being this function's, whose bytes the call did not change), it reads no
  -- byte the caller's shared regions add, and of the caller's stack it writes only its own stack
  -- region
  -- (unit U22c) what a call that lends the stack knows of it: the sp at the call is `sp₀ + d`
  have hA : StackAt f S ι s0 (s.reg Reg.sp).toNat := by
    obtain ⟨x, hx⟩ := hspv
    refine ⟨x, hx, hsp x hx, hal, hstkle, fun d hd h1 h2 => ?_⟩
    cases hr : S.reg Reg.sp with
    | none => rw [hr] at hd; cases hd
    | some es =>
      rw [hr] at hd
      obtain ⟨x', hx', hev⟩ := offOf_sound (ι := ι) hd
      rw [hx] at hx'
      cases hx'
      have hv := h.reg hr
      unfold HasInt at hv
      have hlt := (s.reg Reg.sp).isLt
      have hlt0 := (s0.reg Reg.sp).isLt
      have hx0 := hsp x hx
      omega
  have C := h.lendCtx hs hok hcov hι hcp (fun _ => hA)
  have hprec : g.pre.holds ιc := by
    have := h.callPre (spFacts_holds hsp hal hstkle)
      (stackGlobalFacts_holds hcp hsp hstkle) (C.stackArgFacts_holds hsp hstkle) hpre
    unfold Constr.holds at this ⊢
    rw [Typed.Constr.eval_subst] at this
    exact this
  have hpar0 : ∀ y ∈ f.sig.params, ι0 y = ι y := fun y hy => (h.prot y (param_protected hy)).symm
  have hfm1 : ∀ y, f.FieldByte ι0 y → s1'.mem y = s.mem y :=
    fun y hy => hmem1 y (hfc y hy).2.1 (hfc y hy).2.2
  -- (unit U22c) the slots, the fields of a range lent from the stack, as they were at the call
  have hslw : ∀ p ∈ S.slots, ∀ v, f.spVar = some v →
      HasInt ι (read32 s1'.mem (BitVec.ofInt 32 (ι v + p.1))) p.2 := fun p hp v hv => by
    obtain ⟨r1, r2, r3⟩ := h.slots p hp v hv
    have he : read32 s1'.mem (BitVec.ofInt 32 (ι v + p.1)) = read32 s.mem (BitVec.ofInt 32 (ι v + p.1)) := by
      unfold read32
      congr 1
      refine readLE_congr _ _ 4 _ (fun i hi => ?_)
      have hm := (slot_mem (f := f) (s0 := s0) (hsp v hv) hstkle r1 r2 hi).1
      exact hmem1 _ (hstkio _ hm) (hstksh _ hm)
    rw [he]
    exact r3
  obtain ⟨hN, hgpre, hX, hwr⟩ := C.enter (T := T) (F := F) (by rw [hsp1]) hstkP
    hstkio hstksh hshio (nest_call hstkP hstkle (by rw [hsp1]; exact cs1) (by rw [hsp1]; exact cs2))
    hinreg hprec hn (fun b hb x hk => C.callee_fields h hfm1 hslw hb hk)
  refine hrun (ιc, F) s1' _ hentry hgpre hn hN hX (fun s2 ⟨u, hagu, hds, hm⟩ => hR.ofReach (.done ?_))
  -- (unit U20c) the callee reaches one of its stops: one of this function's, outside `D`
  rcases hds with hd | hds
  case inr =>
    have hpc2 : s2.pc ∈ Sg := hagu.pc ▸ hds
    exact .inr ⟨(hSg _ hpc2).2, (hSg _ hpc2).1⟩
  refine .inl ?_
  obtain ⟨hpc2, hpres, ιg', F', hag, hregs, hpost, -⟩ := hd
  have hr2 : ∀ r, s2.reg r = u.reg r := fun r => (hagu.reg r).symm
  -- (unit U22a) of the caller's stack region the callee wrote only its own: a byte above it, a slot,
  -- is as it was (a range lent read-write lies in a borrowed range, off the stack region), but for
  -- (unit U22c) the ranges lent read-write from the stack
  have hm2 : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x →
      ¬ (Spec.stackRegion s1' g.stack).mem x → ¬ f.LentStk S θ g ι x → s2.mem x = s.mem x :=
    fun x hx0 hx hl => by
      have hxs := hstksh x hx0
      rw [← hagu.mem x (fun hn => hxs hn.1), ← hmem1 x (hstkio x hx0) hxs]
      exact hm x (fun hw => (hwr x hx0 hw).elim hx hl)
  refine ⟨(k + d.len / 2, f.afterCall S g θ (f.callDrops S θ g)), List.mem_singleton_self _, ?_,
    setFrom ι (f.freshAt S) (g.outVars.map ιg'), ?_, fun x hx => ?_⟩
  · rw [← hagu.pc, hpc2, hra1]
  · -- (unit U22b) retained fields: the callee wrote none of their bytes (`fields_kept`)
    have hfl2 : (S.fieldsDropped || f.callDrops S θ g) = false → f.FieldsHold ι0 s2.mem := by
      intro hkeep
      simp only [Bool.or_eq_false_iff] at hkeep
      have hkept := C.fields_kept hkeep.2 hpar0 hN hstkP hfc
      refine (h.fields hkeep.1).frame fun y hy => ?_
      have hxs := (hfc y hy).2.2
      rw [← hagu.mem y (fun hn => hxs hn.1), ← hmem1 y (hfc y hy).2.1 hxs]
      exact hm y (hkept y hy)
    refine afterCall_holds (forget := f.callDrops S θ g) hpf hgv h hok hθ1 hθ2 hag (fun p hp => by rw [hr2]; exact hregs p hp) hpost
      (fun r hr => ?_) (fun p hp hkp x hx => ?_) hfl2
    · have hne : r ≠ Reg.ra := by
        have : ∀ r ∈ preservedRegs, r ≠ Reg.ra := by decide
        exact this r hr
      rw [hr2, hpres r hr, hr1 r hne]
    · obtain ⟨r1, r2, -⟩ := h.slots p hp x hx
      have hsa := h.slotsAbove p hp x hx
      unfold read32
      congr 1
      refine readLE_congr _ _ 4 _ (fun i hi => hm2 _
        (slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi).1 ?_ ?_)
      rotate_left
      · -- (unit U22c) a slot `afterCall` keeps misses every range lent read-write from the stack
        obtain ⟨-, hv⟩ := slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi
        rintro ⟨b, hb, y, hy, hrw, c', n', hr, v, hv', l1, l2⟩
        rw [hx] at hv'
        cases hv'
        unfold Fn.keptSlot at hkp
        have hk := List.all_eq_true.1 hkp b hb
        rw [hy] at hk
        simp only [hrw, hr, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq,
          false_or] at hk
        rw [hv] at l1 l2
        omega
      obtain ⟨-, hv⟩ := slot_mem (f := f) (s0 := s0) (hsp x hx) hstkle r1 r2 hi
      have hb := stackRegion_base (s := s1') (n := g.stack) (by omega)
      have hsz' : (Spec.stackRegion s1' g.stack).size = g.stack := rfl
      have := (s.reg Reg.sp).isLt
      rw [Region.mem_iff (by rw [hsz', hb, hsp1]; omega), hsz', hb, hsp1]
      omega
  · have := f.freshAt_ge S
    exact setFrom_below (by omega)

end NoCompiler.RV32
