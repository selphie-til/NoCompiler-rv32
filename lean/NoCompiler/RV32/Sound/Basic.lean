import NoCompiler.RV32.Sound.Word
import NoCompiler.Typed.Sound.Inv
import NoCompiler.Typed.Sound.Congr
import NoCompiler.Core.Rank

/-
The invariant of a checked RV32 function at a point (`Holds`), and what carries it: the entailment
procedure, fresh variables, register writes, and subtyping along an edge.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- A constraint holds under valuations that agree on its variables alike. -/
theorem holds_congr_vars {ι ι' : Typed.Val} {p : Typed.Constr}
    (h : ∀ y ∈ p.vars, ι y = ι' y) : p.holds ι ↔ p.holds ι' := by
  unfold Typed.Constr.holds; rw [Typed.Constr.eval_congr p h]

/-! ### The peripheral window (unit U14a) -/

/-- A byte of the peripheral window, as a number. -/
theorem ioMem_nat {x : Word} (h : ioMem x) : 0x60000000 ≤ x.toNat ∧ x.toNat < 0x600D0000 := by
  have h' : (x - 0x60000000).toNat < 0xD0000 := h
  bv_omega

/-- A stack region that does not wrap and lies below the window or above it misses it. -/
theorem stackRegion_io {s : State} {n : Nat} (hn : n ≤ (s.reg Reg.sp).toNat)
    (h : n = 0 ∨ (s.reg Reg.sp).toNat ≤ 0x60000000 ∨ 0x600D0000 + n ≤ (s.reg Reg.sp).toNat) :
    ∀ x, (Spec.stackRegion s n).mem x → ¬ ioMem x := by
  intro x hx hio
  have a3 := ioMem_nat hio
  have hx' : (x - (s.reg Reg.sp - BitVec.ofNat 32 n)).toNat < n := hx
  have := (s.reg Reg.sp).isLt
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at hx'
  omega

/-! ### The fields of the borrowed ranges (unit U18a) -/

/-- The address of a word field of a byte range under `ι`: `base + off`, as a word. -/
def fieldAddr (ι : Val) (x : Typed.BytesCap) (fl : Typed.Field) : Word :=
  BitVec.ofInt 32 (x.base.eval ι + fl.off)

/-- The word at each field of each borrowed range is the field's expression (the second half of
    `Cap.Field.holds`; the first half, where the field lies, is a fact of `Fn.globFacts`). -/
def Fn.FieldsHold (f : Fn) (ι : Val) (m : Word → Byte) : Prop :=
  ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → ∀ fl ∈ x.fields,
    HasInt ι (read32 m (fieldAddr ι x fl)) fl.ty

/-- `y` is one of the 4 bytes of a field of a borrowed range under `ι`. -/
def Fn.FieldByte (f : Fn) (ι : Val) (y : Word) : Prop :=
  ∃ b ∈ f.sig.borrow, ∃ x, b.cap.kind = .bytes x ∧ ∃ fl ∈ x.fields, ∃ i, i < 4 ∧
    y = fieldAddr ι x fl + BitVec.ofNat 32 i

/-- The bytes of the fields are clear of the stack region of the entry state `s0`, of the peripheral
    window and of the shared regions of `P`: nothing but the function's own stores could change them.
    `Sig.Pre` and the checker's `fieldsOk` give it (`fields_clear`). -/
def Fn.FieldsClear (f : Fn) (ι : Val) (s0 : State) (P : Perm) : Prop :=
  ∀ y, f.FieldByte ι y → ¬ (Spec.stackRegion s0 f.sig.stack).mem y ∧ ¬ ioMem y ∧ ¬ P.shMem y

/-! ### The invariant -/

/-- The type `S` describes state `s` under valuation `ι`; `ι0` is the entry valuation, which the
    protected variables never leave. -/
def Fn.Saved (f : Fn) (ι0 : Val) (m : Word → Byte) (q : Option (IExpr × IExpr)) : Prop :=
  ∀ p, q = some p →
    (∀ i, i < 4 → f.FieldByte ι0 (BitVec.ofInt 32 (p.1.eval ι0) + BitVec.ofNat 32 i)) ∧
    (∀ ι : Val, (∀ y ∈ f.sig.params, ι0 y = ι y) →
      p.1.eval ι0 = p.1.eval ι ∧ HasInt ι (read32 m (BitVec.ofInt 32 (p.1.eval ι0))) p.2)

theorem Fn.Saved.sub {f : Fn} {ι0 : Val} {m : Word → Byte} {S t : Ty}
    (h : f.Saved ι0 m S.savedWord) (hd : Fn.memorySub S t = true) : f.Saved ι0 m t.savedWord := by
  intro p hp
  have he := (Bool.and_eq_true _ _).mp hd
  have : some p = S.savedWord := by simpa [hp] using he.2
  exact h p this.symm

structure Holds (f : Fn) (ι0 : Val) (S : Ty) (s : State) (ι : Val) : Prop where
  regs : ∀ p ∈ S.regs, HasInt ι (s.reg p.1) p.2
  facts : ∀ p ∈ S.facts, p.holds ι
  /-- The facts of every point (`Fn.globFacts`): they mention protected variables only. -/
  glob : ∀ p ∈ f.globFacts, p.holds ι
  prot : ∀ x ∈ f.protectedVars, ι x = ι0 x
  /-- The stack slots (unit U8): the 4 bytes at `sp₀ + c` (`sp₀` is the value of the variable of
      the entry sp) lie in the stack region, and read as a word that is `int(e)`. Memory is part
      of the invariant only here. -/
  slots : ∀ p ∈ S.slots, ∀ x, f.spVar = some x →
    -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      HasInt ι (read32 s.mem (BitVec.ofInt 32 (ι x + p.1))) p.2
  /-- (unit U8-6) sp is not above its entry value (`sp₀`, the value of the entry sp's variable) and not
      below `sp₀ - stack`, the bottom of the stack region. -/
  spLe : ∀ x, f.spVar = some x →
    ((s.reg Reg.sp).toNat : Int) ≤ ι x ∧ ι x - f.sig.stack ≤ ((s.reg Reg.sp).toNat : Int)
  /-- (unit U8-6) Every slot is at or above the current sp, so the bytes of a slot are not among
      those that lowering sp puts at or above it from below (`Perm.gained`). -/
  slotsAbove : ∀ p ∈ S.slots, ∀ x, f.spVar = some x → ((s.reg Reg.sp).toNat : Int) ≤ ι x + p.1
  /-- (unit U18a) The fields of the borrowed ranges hold, under the entry valuation (they mention
      parameters only). -/
  fields : S.fieldsDropped = false → f.FieldsHold ι0 s.mem
  saved : f.Saved ι0 s.mem S.savedWord

theorem spVar_protected {f : Fn} {x : Var} (h : f.spVar = some x) : x ∈ f.protectedVars := by
  unfold Fn.spVar at h
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, Typed.lookup_mem h, rfl⟩)

open Interval in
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

theorem smallSeparation_sound {f : Fn} {S : Ty} {ι : Val} {p : Constr}
    (he : f.smallSeparation S p = true) (h : ∀ q ∈ (f.sty S).hyps, q.holds ι) : p.holds ι := by
  have hv := Interval.boundsOf_sound (facts := (f.sty S).facts) (ι := ι) (by
    intro q hq
    exact h q (List.mem_append_left _ hq))
  unfold Fn.smallSeparation at he
  split at he
  · rcases Bool.or_eq_true_iff.mp he with hle | ht
    · simp only [Constr.holds, Constr.eval, Bool.or_eq_true]
      exact (Bool.or_eq_true_iff.mp hle).imp (affineLe_sound hv) (affineLe_sound hv)
    · obtain ⟨t, ht, he⟩ := List.any_eq_true.mp ht
      have hp := h f.sig.pre (by simp [Fn.sty, STy.hyps, Fn.globFacts])
      refine STy.ent_sound he ?_
      intro q hq
      simp only [STy.hyps, List.filterMap_nil, List.append_nil, List.mem_singleton] at hq
      subst q
      exact Typed.Constr.eval_of_conjunct ht hp
  · contradiction

theorem ent_sound {f : Fn} {S : Ty} {ι : Val} {p : Constr}
    (he : f.ent S p = true) (h : ∀ q ∈ (f.sty S).hyps, q.holds ι) : p.holds ι := by
  simp only [Fn.ent, Bool.or_eq_true, beq_iff_eq] at he
  rcases he with (hf | hb) | he
  · have e := Constr.eval_fold ι p
    simpa [hf, Constr.eval, Constr.holds] using e.symm
  · exact smallSeparation_sound hb h
  · exact STy.ent_sound he h

namespace Holds
variable {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}

theorem ent (h : Holds f ι0 S s ι) {ψ : Constr} (he : f.ent S ψ = true) : ψ.holds ι :=
  ent_sound he (by
    intro p hp
    simp only [Fn.sty, STy.hyps, List.filterMap_nil, List.append_nil, List.mem_append] at hp
    exact hp.elim (h.glob p) (h.facts p))

/-- No state has a `dead` type (unit U11): a fact `p` holds, and `¬p` follows. -/
theorem not_dead (h : Holds f ι0 S s ι) (hd : f.dead S = true) : False := by
  unfold Fn.dead at hd
  obtain ⟨p, hp, hn⟩ := List.any_eq_true.1 hd
  have h1 := h.facts p hp
  have h2 := h.ent hn
  simp only [Constr.holds, Constr.eval, Bool.not_eq_true'] at h1 h2
  rw [h1] at h2; cases h2

/-- `a ≡ b (mod 2^32)`. -/
theorem entEq (h : Holds f ι0 S s ι) {a b : IExpr} (he : f.entEq S a b = true) :
    (a.eval ι - b.eval ι) % 2 ^ 32 = 0 := by
  unfold Fn.entEq at he
  rcases Bool.or_eq_true _ _ ▸ he with he | he
  · simp [IExpr.eval_of_same he ι]
  · have := h.ent he
    simp only [Constr.holds, eqMod32, Constr.eval, decide_eq_true_eq, IExpr.eval_sub] at this
    exact_mod_cast this

/-- A register's recorded type holds of it. -/
theorem reg (h : Holds f ι0 S s ι) {r : Reg} {e : IExpr} (hr : S.reg r = some e) :
    HasInt ι (s.reg r) e := by
  unfold Ty.reg at hr
  split at hr
  · rename_i h0; cases hr; subst h0; simp [State.reg, HasInt]
  · exact h.regs _ (Typed.lookup_mem hr)

end Holds

/-! ### Fresh variables -/

theorem Ty.le_maxVar_reg {S : Ty} {p : Reg × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar
  have := Typed.foldr_max_le (fun p : Reg × IExpr => p.2.maxVar) S.regs p hp
  omega

theorem Ty.le_maxVar_fact {S : Ty} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar
  have := Typed.foldr_max_le Constr.maxVar S.facts p hp
  omega

theorem Ty.le_maxVar_slot {S : Ty} {p : Int × IExpr} (hp : p ∈ S.slots) : p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar
  have := Typed.foldr_max_le (fun p : Int × IExpr => p.2.maxVar) S.slots p hp
  omega

/-- `ι` with `x` set to `v`. -/
def setVal (ι : Val) (x : Var) (v : Int) : Val := fun y => if y = x then v else ι y

/-- The invariant ignores a variable above the type's and below none of the protected ones. -/
theorem Holds.fresh {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    {x : Var} (hx : S.maxVar < x) (hxf : f.fresh ≤ x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (v : Int) : Holds f ι0 S s (setVal ι x v) := by
  refine ⟨fun p hp' => (h.regs p hp').of_eq (Typed.IExpr.eval_congr_max (fun y hy => ?_)),
    fun p hp' => ?_, fun p hp' => ?_, fun y hy => ?_, fun p hp' y hy => ?_, fun y hy => ?_,
    fun p hp' y hy => ?_, h.fields, h.saved⟩
  · have := Ty.le_maxVar_reg hp'
    have : y ≠ x := by omega
    simp [setVal, this]
  · exact (Typed.Constr.holds_congr (fun y hy => by
      have := Ty.le_maxVar_fact hp'
      have : y ≠ x := by omega
      simp [setVal, this])).1 (h.facts p hp')
  · exact (holds_congr_vars (fun y hy => by
      have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y (hgv p hp' y hy)) hxf)
      simp [setVal, this])).1 (h.glob p hp')
  · have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y hy) hxf)
    simp only [setVal, this, ↓reduceIte]; exact h.prot y hy
  · obtain ⟨h1, h2, h3⟩ := h.slots p hp' y hy
    have hyx : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf)
    have hy' : setVal ι x v y = ι y := by simp [setVal, hyx]
    refine ⟨h1, h2, ?_⟩
    rw [hy']
    exact h3.of_eq (Typed.IExpr.eval_congr_max (fun z hz => by
      have := Ty.le_maxVar_slot hp'
      have : z ≠ x := by omega
      simp [setVal, this]))
  · have hyx : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf)
    simp only [setVal, hyx, ↓reduceIte]
    exact h.spLe y hy
  · have hyx : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y (spVar_protected hy)) hxf)
    simp only [setVal, hyx, ↓reduceIte]
    exact h.slotsAbove p hp' y hy

theorem setVal_hasInt (ι : Val) (x : Var) (w : Word) : HasInt (setVal ι x w.toNat) w (.var x) := by
  simp [HasInt, setVal]

/-! ### Register writes -/

theorem State.reg_setReg_self (s : State) {rd : Reg} (h : rd ≠ 0) (v : Word) :
    (s.setReg rd v).reg rd = v := by
  simp [State.setReg, State.reg, h, State.upd]

theorem State.reg_setReg_ne (s : State) {rd r : Reg} (h : r ≠ rd) (v : Word) :
    (s.setReg rd v).reg r = s.reg r := by
  by_cases h0 : rd = 0
  · subst h0; simp [State.setReg]
  · simp [State.setReg, State.reg, h0, State.upd, h]

theorem State.reg_setPc (s : State) (p : Word) (r : Reg) : (s.setPc p).reg r = s.reg r := rfl

theorem State.mem_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  unfold State.setReg
  split <;> rfl

namespace Holds
variable {f : Fn} {ι0 : Val} {S : Ty} {s s' : State} {ι : Val}

/-- Writing `rd` with a word of type `e`. `hsp` is what the new sp must satisfy (`spLe`, and every
    slot of `S` at or above it): `setReg` gets it from `rd ≠ sp`, and the sp rule shows it. -/
theorem setReg_gen (h : Holds f ι0 S s ι) (rd : Reg) {e : IExpr} {v : Word} (hv : HasInt ι v e)
    (hsp : ∀ x, f.spVar = some x →
      ((((s.setReg rd v).reg Reg.sp).toNat : Int) ≤ ι x ∧
        ι x - f.sig.stack ≤ (((s.setReg rd v).reg Reg.sp).toNat : Int)) ∧
      ∀ p ∈ S.slots, (((s.setReg rd v).reg Reg.sp).toNat : Int) ≤ ι x + p.1) :
    Holds f ι0 (S.setReg rd e) (s.setReg rd v) ι := by
  by_cases h0 : rd = 0
  · subst h0; simpa [Ty.setReg, State.setReg] using h
  refine ⟨fun p hp => ?_, ?_, h.glob, ?_, ?_, fun x hx => (hsp x hx).1, fun p hp x hx => ?_,
    by rw [State.mem_setReg]; unfold Ty.setReg; split <;> exact h.fields, by rw [State.mem_setReg]; unfold Ty.setReg; split <;> exact h.saved⟩
  · simp only [Ty.setReg, h0, ↓reduceIte, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with rfl | ⟨hp, hne⟩
    · rw [State.reg_setReg_self s h0]; exact hv
    · rw [State.reg_setReg_ne s hne]; exact h.regs p hp
  · simpa [Ty.setReg, h0] using h.facts
  · simpa [Ty.setReg, h0] using h.prot
  · intro p hp x hx
    rw [State.mem_setReg]
    exact h.slots p (by simpa [Ty.setReg, h0] using hp) x hx
  · exact (hsp x hx).2 p (by simpa [Ty.setReg, h0] using hp)

/-- Writing a register other than sp with a word of type `e`. -/
theorem setReg (h : Holds f ι0 S s ι) (rd : Reg) (hne : rd ≠ Reg.sp) {e : IExpr} {v : Word}
    (hv : HasInt ι v e) : Holds f ι0 (S.setReg rd e) (s.setReg rd v) ι :=
  h.setReg_gen rd hv fun x hx => by
    rw [State.reg_setReg_ne s (Ne.symm hne)]
    exact ⟨h.spLe x hx, fun p hp => h.slotsAbove p hp x hx⟩

theorem addFacts (h : Holds f ι0 S s ι) {ps : List Constr} (hp : ∀ p ∈ ps, p.holds ι) :
    Holds f ι0 (S.addFacts ps) s ι :=
  ⟨h.regs, fun p hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hp p hm
    · exact h.facts p hm, h.glob, h.prot, h.slots, h.spLe, h.slotsAbove, h.fields, h.saved⟩

/-- The same registers and memory: a state that differs only in its pc. -/
theorem of_regs (h : Holds f ι0 S s ι) (hr : ∀ r, s'.reg r = s.reg r) (hm : s'.mem = s.mem) :
    Holds f ι0 S s' ι :=
  ⟨fun p hp => by rw [hr]; exact h.regs p hp, h.facts, h.glob, h.prot, fun p hp x hx => by
    rw [hm]; exact h.slots p hp x hx, fun x hx => by rw [hr]; exact h.spLe x hx,
    fun p hp x hx => by rw [hr]; exact h.slotsAbove p hp x hx, by rw [hm]; exact h.fields, by rw [hm]; exact h.saved⟩

/-- Writing `rd` with an unknown word. -/
theorem setAny (h : Holds f ι0 S s ι) (rd : Reg) (hne : rd ≠ Reg.sp) {x : Var} {v : Word}
    (hv : ι x = v.toNat) : Holds f ι0 (S.setAny rd x) (s.setReg rd v) ι := by
  refine (h.setReg rd hne (hasInt_var ι v x hv)).addFacts ?_
  have := v.isLt
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

end Holds

/-! ### Subtyping and edges -/

theorem factSame_sound {ι : Val} {p q : Constr}
    (h : Fn.factSame p q = true) (hq : q.holds ι) : p.holds ι := by
  simp only [Fn.factSame, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact hq
  · cases p <;> cases q <;> try cases h
    rename_i a b c d
    have hn := IExpr.eval_of_same h ι
    simp only [IExpr.eval_sub] at hn
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hq ⊢
    omega

theorem sharedFacts_sound {ι : Val} {need facts : List Constr} (h : Fn.sharedFacts need facts = true)
    (hf : ∀ p ∈ facts, p.holds ι) : ∀ p ∈ need, p.holds ι := by
  induction facts generalizing need with
  | nil => cases need <;> simp_all [Fn.sharedFacts]
  | cons q qs ih =>
    have ht : ∀ p ∈ qs, p.holds ι := fun p hp => hf p (List.mem_cons_of_mem _ hp)
    cases need with
    | nil => simp
    | cons p ps =>
      unfold Fn.sharedFacts at h
      cases he : Fn.factSame p q with
      | true =>
        simp only [he, ↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact factSame_sound he (hf _ (List.mem_cons_self ..))
        · exact ih h ht x hx
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h ht

private theorem subId_sound {f : Fn} {ι0 ι : Val} {S t : Ty} {s : State}
    (h : Holds f ι0 S s ι) (hid : Fn.subId S t = true) : Holds f ι0 t s ι := by
  simp only [Fn.subId, Bool.and_eq_true] at hid
  obtain ⟨⟨⟨hr, hs⟩, hf⟩, hd⟩ := hid
  have hregs : ∀ p ∈ t.regs, HasInt ι (s.reg p.1) p.2 := by
    simp only [Fn.sameRegs, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    rcases hr with he | hr
    · rw [← he]; exact h.regs
    · intro p hp
      have hpair := hr p hp
      cases hv : S.reg p.1 with
      | none => simp [hv] at hpair
      | some v =>
        simp only [hv, Bool.or_eq_true, decide_eq_true_eq] at hpair
        rcases hpair with he | he
        · subst v
          exact h.reg hv
        · exact (h.reg hv).of_eq (IExpr.eval_of_same he ι)
  have hslot (p : Int × IExpr) (hp : p ∈ t.slots) :
      ∃ q ∈ S.slots, q.1 = p.1 ∧ q.2.eval ι = p.2.eval ι := by
    simp only [Fn.sameSlots, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    rcases hs with he | hs
    · exact ⟨p, he ▸ hp, rfl, rfl⟩
    · have hpair := hs p hp
      cases hv : S.slots.lookup p.1 with
      | none => simp [hv] at hpair
      | some v =>
        simp only [hv, Bool.or_eq_true, decide_eq_true_eq] at hpair
        exact ⟨(p.1, v), Typed.lookup_mem hv, rfl, hpair.elim
          (fun e => congrArg (fun a : IExpr => a.eval ι) e) (fun e => IExpr.eval_of_same e ι)⟩
  refine ⟨hregs, sharedFacts_sound hf h.facts, h.glob, h.prot, ?_, h.spLe, ?_, fun ht => h.fields (by simpa [ht] using ((Bool.and_eq_true _ _).mp hd).1), h.saved.sub hd⟩
  · intro p hp x hx
    obtain ⟨q, hq, he, hev⟩ := hslot p hp
    obtain ⟨hl, hu, hw⟩ := h.slots q hq x hx
    exact ⟨by rwa [← he], by rwa [← he], by rw [← he]; exact hw.of_eq hev⟩
  · intro p hp x hx
    obtain ⟨q, hq, he, -⟩ := hslot p hp
    rw [← he]
    exact h.slotsAbove q hq x hx

theorem sub_sound {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {θ : Subst} (hθ : ∀ p ∈ θ, p.1 ∉ f.protectedVars)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (hsub : f.sub S θ S' = true) : Holds f ι0 S' s (IExpr.upd ι θ) := by
  simp only [Fn.sub, Bool.or_eq_true, Bool.and_eq_true] at hsub
  obtain ⟨hd, hsub⟩ := hsub
  rcases hsub with ⟨hempty, hid⟩ | hsub
  · have hnil : θ = [] := by simpa using hempty
    subst θ
    exact subId_sound h hid
  simp only [List.all_eq_true] at hsub
  obtain ⟨⟨hf, hr⟩, hsl⟩ := hsub
  have hupd : ∀ y ∈ f.protectedVars, IExpr.upd ι θ y = ι y := fun y hy =>
    Typed.upd_of_not_mem (fun p hp e => hθ p hp (e ▸ hy))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_, fun p hp y hy => ?_,
    fun y hy => ?_, fun p hp y hy => ?_, fun ht => h.fields (by simpa [ht] using ((Bool.and_eq_true _ _).mp hd).1), h.saved.sub hd⟩
  · have := hr p hp
    split at this
    · rename_i e he
      exact (h.reg he).congr' (by have := h.entEq this; simpa using this)
    · cases this
  · rcases hf with hf | hf
    · cases θ with
      | nil => exact sharedFacts_sound hf h.facts p hp
      | cons t ts =>
        have := sharedFacts_sound hf h.facts (p.subst (t :: ts)) (List.mem_map_of_mem hp)
        simpa [Constr.holds] using this
    · have := h.ent (hf p hp)
      simpa [Constr.holds] using this
  · exact (holds_congr_vars (ι := IExpr.upd ι θ) (ι' := ι) (fun y hy => hupd y (hgv p hp y hy))).2 (h.glob p hp)
  · rw [hupd x hx]; exact h.prot x hx
  · have := hsl p hp
    split at this
    · rename_i e he
      have hm := Typed.lookup_mem he
      obtain ⟨r1, r2, r3⟩ := h.slots _ hm y hy
      have hyp : IExpr.upd ι θ y = ι y := hupd y (spVar_protected hy)
      refine ⟨by simpa using r1, by simpa using r2, ?_⟩
      rw [hyp]
      exact r3.congr' (by have := h.entEq this; simpa using this)
    · cases this
  · rw [hupd y (spVar_protected hy)]; exact h.spLe y hy
  · have := hsl p hp
    split at this
    · rename_i e he
      have := h.slotsAbove _ (Typed.lookup_mem he) y hy
      rw [hupd y (spVar_protected hy)]
      exact this
    · cases this

/-- The loops as `Core.Span`s, for the rank (the points are in the order of their indices). -/
def Fn.spans (f : Fn) : List (Core.Span Val) :=
  f.loops.map fun L => ⟨L.head, L.last, L.meas.eval⟩

theorem loopAt_some {f : Fn} {k : Nat} {L : Typed.Loop} (h : f.loopAt k = some L) :
    L ∈ f.loops ∧ L.head = k := by
  unfold Fn.loopAt at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

/-- An edge carries the invariant to its target's recorded type, and gives what the rank needs:
    it leaves no tail (U16), a forward edge keeps the measure of every loop holding both ends (other
    than at the head, from below), a backward edge enters a tail (U16) or goes to the head of a loop
    holding its source and lowers that loop's (non-negative) measure. -/
theorem edgeOk_sound {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) {k : Option Nat} {k' : Nat} {θ : Subst}
    (he : f.edgeOk k S S' k' θ = true) :
    k' < f.size ∧ Holds f ι0 S' s (IExpr.upd ι θ) ∧
    (∀ k₀, k = some k₀ → f.tailsClosed k₀ k' = true) ∧
    (∀ k₀, k = some k₀ → ∀ K ∈ f.spans, K.Inside k₀ → K.Inside k' →
      (k₀ < k' ∨ K.head ≠ k') → K.meas (IExpr.upd ι θ) = K.meas ι) ∧
    (∀ k₀, k = some k₀ → k' ≤ k₀ → f.entersTail k₀ k' = true ∨ ∃ K ∈ f.spans,
      K.head = k' ∧ K.Inside k₀ ∧
        (f.sig.isPartial = false → 0 ≤ K.meas ι ∧ K.meas (IExpr.upd ι θ) < K.meas ι)) := by
  unfold Fn.edgeOk at he
  simp only [Bool.or_eq_true] at he
  rcases he with he | he
  rotate_left
  · -- a dead type (U11): no state has it
    simp only [Bool.and_eq_true] at he
    exact (h.not_dead he.2).elim
  unfold Fn.edgeOk0 Fn.edgeOkWith at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨hk', hθ⟩, hsub⟩, hcl⟩, hback⟩ := he
  have hθp : ∀ p ∈ θ, p.1 ∉ f.protectedVars := fun p hp => by
    have := hθ p hp
    simp only [Bool.not_eq_true'] at this
    simpa using this.1
  refine ⟨hk', sub_sound h hθp hgv hsub, fun k₀ hk₀ => by subst hk₀; exact hcl,
    fun k₀ hk₀ K hK hin hin' hlt => ?_, fun k₀ hk₀ hle => ?_⟩
  · subst hk₀
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
    simp only [Core.Span.Inside] at hin hin'
    apply IExpr.eval_congr
    intro x hx
    apply Typed.upd_of_not_mem
    intro p hp e
    have h2 := (hθ p hp).2 L hL
    have hik : inLoop L k₀ = true := by simp [inLoop]; omega
    have hik' : inLoop L k' = true := by simp [inLoop]; omega
    have hnb : (decide (k' ≤ k₀) && L.head == k') = false := by
      rcases hlt with hlt | hlt
      · simp; omega
      · simp; intro _ e; exact hlt (by rw [e])
    simp only [hnb, hik, hik', Bool.not_false, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.not_eq_true'] at h2
    have hc := List.contains_iff_mem.2 (e ▸ hx)
    rw [h2] at hc; cases hc
  · subst hk₀
    have hb : decide (k' ≤ k₀) = true := by simpa using hle
    simp only [hb, ↓reduceIte, Bool.or_eq_true] at hback
    rcases hback with hback | hback
    · exact .inl hback
    right
    split at hback
    · rename_i L k₁ hL hk₁
      cases hk₁
      simp only [Bool.and_eq_true] at hback
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hback
      obtain ⟨hin, hm⟩ := hback
      obtain ⟨hLm, hLh⟩ := loopAt_some hL
      simp only [inLoop, Bool.and_eq_true, decide_eq_true_eq] at hin
      refine ⟨⟨L.head, L.last, L.meas.eval⟩, List.mem_map.2 ⟨L, hLm, rfl⟩, hLh, hin, fun hp => ?_⟩
      rcases hm with hm | ⟨h0, hlt⟩
      · rw [hp] at hm; cases hm
      have h0' := h.ent h0
      have hlt' := h.ent hlt
      simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq, IExpr.eval_lit,
        IExpr.eval_add, IExpr.eval_subst] at h0' hlt'
      exact ⟨h0', by simp only; omega⟩
    · cases hback

theorem edge_sound {f : Fn} {S : Ty} {k : Option Nat} {k' : Nat}
    (he : f.edge k S k' = true) : ∃ S' θ, f.tyAt k' = some S' ∧ f.edgeOk k S S' k' θ = true := by
  unfold Fn.edge at he
  split at he
  · cases he
  · rename_i S' hS'
    simp only [Bool.or_eq_true, Option.any_eq_true] at he
    rcases he with ((hid | ⟨θ, _, hθ⟩) | he) | ⟨θ, _, hθ⟩
    · refine ⟨S', [], hS', ?_⟩
      apply (Bool.or_eq_true _ _).mpr
      left
      simp only [Fn.edgeId, Fn.edgeOkWith, Bool.and_eq_true] at hid
      simp only [Fn.edgeOk0, Fn.edgeOkWith, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hid.1.1.1.1, hid.1.1.1.2⟩, by have hd : Fn.memorySub S S' = true := ((Bool.and_eq_true _ _).mp (by simpa only [Fn.subId] using hid.1.1.2)).2; simp [Fn.sub, hid.1.1.2, hd]⟩, hid.1.2⟩, hid.2⟩
    · exact ⟨S', θ, hS', (Bool.or_eq_true _ _).mpr (.inl (Bool.and_eq_true _ _ |>.mp hθ).2)⟩
    · exact ⟨S', _, hS', he⟩
    · exact ⟨S', θ, hS', (Bool.or_eq_true _ _).mpr (.inl hθ)⟩

end NoCompiler.RV32
