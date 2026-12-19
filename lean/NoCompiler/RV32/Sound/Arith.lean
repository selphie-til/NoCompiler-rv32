import NoCompiler.RV32.Sound.Basic

/-
The arithmetic rules of the RV32 checker (`Form.tyx`, RV32/Check.lean), proved: each form's type
describes the word the instruction writes (`Form.sound`), with the fresh variable `x` the type may use
given a value (the witness) under which its facts hold.

What the machine computes is read off `exec` (`evalI`, `evalSh`, `evalR`) and written as `Form.Writes`;
the lemmas below are about words only (`BitVec 32`), so they do not depend on the instruction.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### Words -/

theorem and_low_val (u w : Word) (k : Nat) (hw : w.toNat = 2 ^ k - 1) :
    (u &&& w).toNat = u.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, hw, Nat.and_two_pow_sub_one_eq_mod]

theorem and_le_right (u w : Word) : (u &&& w).toNat ≤ w.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- A mask of the high bits, `2^32 - 2^k`, clears the low `k` bits. -/
theorem and_high_val (u w : Word) (k : Nat) (hk : k ≤ 32) (hw : w.toNat = 2 ^ 32 - 2 ^ k) :
    (u &&& w).toNat = u.toNat - u.toNat % 2 ^ k := by
  have hH : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.one_mul, Nat.sub_add_cancel hk]
  have e : u.toNat &&& (2 ^ 32 - 2 ^ k) = (u.toNat >>> k) <<< k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hH, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases h1 : k ≤ i
    · have : k + (i - k) = i := by omega
      simp only [h1, decide_true, Bool.true_and, this]
      by_cases h2 : i - k < 32 - k
      · simp [h2]
      · have h2' : ¬ i - k < 32 - k := h2
        have : u.toNat.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have := u.isLt
          calc u.toNat < 2 ^ 32 := this
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        simp [h2', this]
    · simp [h1]
  rw [BitVec.toNat_and, hw, e, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.div_add_mod u.toNat (2 ^ k)
  rw [Nat.mul_comm]
  omega

/-- A logical right shift by `n ≤ 32` leaves `32 - n` bits. -/
theorem shr_lt (u : Word) (n : Nat) (hn : n ≤ 32) : (u >>> n).toNat < 2 ^ (32 - n) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := u.isLt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2
  rw [← Nat.pow_add, Nat.sub_add_cancel hn]
  exact this

theorem bool32_le (b : Bool) : (bool32 b).toNat ≤ 1 := by
  cases b <;> simp [bool32]

/-! ### `int(e)` -/

theorem hasInt_sub {ι : Val} {a b : Word} {e1 e2 : IExpr} (h1 : HasInt ι a e1) (h2 : HasInt ι b e2) :
    HasInt ι (a - b) (e1.sub e2) := by
  unfold HasInt at *
  rw [BitVec.toNat_sub, IExpr.eval_sub]
  omega

/-- A word that is the constant `c` modulo 2^32 is `c mod 2^32`. -/
theorem hasInt_lit_toNat {ι : Val} {w : Word} {c : Int} (h : HasInt ι w (.lit c)) :
    w.toNat = (c % 2 ^ 32).toNat := by
  unfold HasInt at h
  rw [IExpr.eval_lit] at h
  have := w.isLt
  omega

theorem hasInt_mul_lit {ι : Val} {a w : Word} {e : IExpr} {c : Int} (h : HasInt ι a e)
    (hw : HasInt ι w (.lit c)) : HasInt ι (a * w) (e.smul c) := by
  unfold HasInt at *
  rw [IExpr.eval_lit] at hw
  rw [BitVec.toNat_mul, IExpr.eval_smul]
  rw [Int.natCast_emod, Int.natCast_mul, c32, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
    Int.mul_emod, h, hw, ← Int.mul_emod, Int.mul_comm]

theorem hasInt_not {ι : Val} {a w : Word} {e : IExpr} (h : HasInt ι a e)
    (hw : HasInt ι w (.lit (-1))) : HasInt ι (a ^^^ w) ((IExpr.lit (-1)).sub e) := by
  have hw' := hasInt_lit_toNat hw
  have hw1 : w = BitVec.allOnes 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [hw', BitVec.toNat_allOnes]
    omega
  subst hw1
  rw [BitVec.xor_allOnes]
  unfold HasInt at *
  rw [BitVec.toNat_not, IExpr.eval_sub, IExpr.eval_lit]
  have := a.isLt
  omega

/-- `a mod 2^32 = u`-congruent integers agree modulo `2^k`, `k ≤ 32`: `a - u mod 2^k` is a
    multiple of `2^k`. -/
theorem dvd_sub_mod {u : Nat} {a : Int} {k : Nat} (hk : k ≤ 32) (h : (u : Int) % 2 ^ 32 = a % 2 ^ 32) :
    (a - ((u % 2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
  have hd : ((2 ^ k : Nat) : Int) ∣ 2 ^ 32 := by
    have : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
    exact_mod_cast this
  have h1 : a % ((2 ^ k : Nat) : Int) = (u : Int) % ((2 ^ k : Nat) : Int) := by
    rw [← Int.emod_emod_of_dvd a hd, ← h, Int.emod_emod_of_dvd _ hd]
  rw [Int.sub_emod, Int.natCast_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), h1]
  simp

/-! ### What an instruction writes -/

/-- The word `v` an instruction of this form writes, as `exec` computes it. -/
def Form.Writes (form : Form) (s : State) (v : Word) : Prop :=
  match form with
  | .addi rs1 imm => v = s.reg rs1 + imm.signExtend 32
  | .add rs1 rs2 => v = s.reg rs1 + s.reg rs2
  | .slli rs1 sh => v = s.reg rs1 <<< sh.toNat
  | .const w => v = w
  | .sub rs1 rs2 => v = s.reg rs1 - s.reg rs2
  | .sll rs1 rs2 => v = s.reg rs1 <<< ((s.reg rs2).toNat % 32)
  | .srl rs1 rs2 => v = s.reg rs1 >>> ((s.reg rs2).toNat % 32)
  | .mul rs1 rs2 => v = s.reg rs1 * s.reg rs2
  | .xori rs1 imm => v = s.reg rs1 ^^^ imm.signExtend 32
  | .andi rs1 imm => v = s.reg rs1 &&& imm.signExtend 32
  | .and rs1 rs2 => v = s.reg rs1 &&& s.reg rs2
  | .or rs1 rs2 => v = s.reg rs1 ||| s.reg rs2
  | .ori rs1 imm => v = evalI .ori (s.reg rs1) (imm.signExtend 32)
  | .srli rs1 sh => v = s.reg rs1 >>> sh.toNat
  | .srai rs1 sh => v = evalSh .srai (s.reg rs1) sh.toNat
  | .mulhu rs1 rs2 => v = evalR .mulhu (s.reg rs1) (s.reg rs2)
  | .div rs1 rs2 => v = rvDiv (s.reg rs1) (s.reg rs2)
  | .rem rs1 rs2 => v = rvRem (s.reg rs1) (s.reg rs2)
  | .divu rs1 rs2 => v = rvDivu (s.reg rs1) (s.reg rs2)
  | .remu rs1 rs2 => v = rvRemu (s.reg rs1) (s.reg rs2)
  | .sltiu rs1 imm => v = bool32 ((s.reg rs1).ult (imm.signExtend 32))
  | .slti rs1 imm => v = evalI .slti (s.reg rs1) (imm.signExtend 32)
  | .sltu rs1 rs2 => v = evalR .sltu (s.reg rs1) (s.reg rs2)
  | .slt rs1 rs2 => v = evalR .slt (s.reg rs1) (s.reg rs2)
  | .any => True

/-- The registers' types hold whatever value the fresh variable `x` has. -/
def RegsFresh (S : Ty) (s : State) (ι : Val) (x : Var) : Prop :=
  ∀ r e, S.reg r = some e → ∀ t : Int, HasInt (setVal ι x t) (s.reg r) e

theorem regsFresh_of_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {x : Var}
    (h : Holds f ι0 S s ι) (hx : S.maxVar < x) : RegsFresh S s ι x := by
  intro r e hr t
  have hh := h.reg hr
  unfold Ty.reg at hr
  split at hr
  · cases hr
    rename_i h0
    subst h0
    simp [State.reg, HasInt]
  · have hm : e.maxVar ≤ S.maxVar := Ty.le_maxVar_reg (Typed.lookup_mem hr)
    refine hh.of_eq (IExpr.eval_congr_max (fun y hy => ?_))
    have : y ≠ x := by omega
    simp [setVal, this]

/-- A register whose type is a constant. -/
theorem hasInt_of_litOf {S : Ty} {s : State} {ι : Val}
    (hr : ∀ r e, S.reg r = some e → HasInt ι (s.reg r) e) {rs : Reg} {c : Int}
    (h : litOf (S.reg rs) = some c) : HasInt ι (s.reg rs) (.lit c) := by
  unfold litOf at h
  obtain ⟨e, he, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · rename_i hne
    cases h2
    have := hr rs e he
    have hev : e.eval ι = e.const := by
      simp only [List.isEmpty_iff] at hne
      simp [IExpr.eval, hne]
    unfold HasInt at *
    rw [IExpr.eval_lit]
    omega
  · cases h2

private theorem reg_eq_of_litOf {S : Ty} {s : State} {ι : Val}
    (hr : ∀ r e, S.reg r = some e → HasInt ι (s.reg r) e) {r : Reg} {c : Int}
    (h : litOf (S.reg r) = some c) : s.reg r = BitVec.ofInt 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  exact hasInt_lit_toNat (hasInt_of_litOf hr h)

theorem Form.ty_sound {S : Ty} {s : State} {ι : Val}
    (hr : ∀ r e, S.reg r = some e → HasInt ι (s.reg r) e) {form : Form} {v : Word}
    (hv : form.Writes s v) {e : IExpr} (he : form.ty S = some e) : HasInt ι v e := by
  cases form with
  | addi rs1 imm =>
    simp only [Form.ty, Option.map_eq_some_iff] at he
    obtain ⟨a, ha, rfl⟩ := he
    subst hv
    exact hasInt_add (hr _ _ ha) (hasInt_signExtend ι imm)
  | add rs1 rs2 =>
    simp only [Form.ty] at he
    split at he
    · rename_i a b ha hb
      cases he
      subst hv
      exact hasInt_add (hr _ _ ha) (hr _ _ hb)
    · cases he
  | slli rs1 sh =>
    simp only [Form.ty] at he
    split at he
    · rename_i c hc
      cases he
      rw [hv, reg_eq_of_litOf hr hc]
      simp only [HasInt, IExpr.eval_lit]
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
      subst hv
      exact hasInt_shl (hr _ _ ha) _
  | const w =>
    simp only [Form.ty, Option.some.injEq] at he
    subst he; rw [hv]
    simp only [HasInt, IExpr.eval_lit]
  | sub rs1 rs2 =>
    simp only [Form.ty] at he
    split at he
    · rename_i a b ha hb
      cases he
      subst hv
      exact hasInt_sub (hr _ _ ha) (hr _ _ hb)
    · cases he
  | sll rs1 rs2 =>
    simp only [Form.ty] at he
    split at he
    · rename_i a c ha hc
      cases he
      subst hv
      have hl := hasInt_lit_toNat (hasInt_of_litOf hr hc)
      have : (s.reg rs2).toNat % 32 = (c % 32).toNat := by omega
      rw [this]
      exact hasInt_shl (hr _ _ ha) _
    · cases he
  | srl rs1 rs2 => simp [Form.ty] at he
  | mul rs1 rs2 =>
    simp only [Form.ty] at he
    split at he
    · rename_i a c ha hc
      cases he
      subst hv
      exact hasInt_mul_lit (hr _ _ ha) (hasInt_of_litOf hr hc)
    · split at he
      · rename_i hn c b hc hb
        cases he
        subst hv
        rw [BitVec.mul_comm]
        exact hasInt_mul_lit (hr _ _ hb) (hasInt_of_litOf hr hc)
      · cases he
  | xori rs1 imm =>
    simp only [Form.ty] at he
    split at he
    · rename_i hi
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
      subst hv
      have hw : HasInt ι (imm.signExtend 32) (.lit (-1)) := by
        have := hasInt_signExtend ι imm
        rwa [hi] at this
      exact hasInt_not (hr _ _ ha) hw
    · cases he
  | andi rs1 imm =>
    change ((litOf (S.reg rs1)).bind fun c =>
      if BitVec.ofInt 32 c = 0 ∧ maskWitness imm then none
      else some (.lit (BitVec.ofInt 32 c &&& imm.signExtend 32).toNat)) = some e at he
    obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.1 he
    split at he
    · cases he
    · cases he
      rw [hv, reg_eq_of_litOf hr hc]
      simp only [HasInt, IExpr.eval_lit]
  | srli rs1 sh | srai rs1 sh =>
    simp only [Form.ty, Option.map_eq_some_iff] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [hv, reg_eq_of_litOf hr hc]
    simp only [HasInt, IExpr.eval_lit]
  | sltiu rs1 imm | slti rs1 imm | ori rs1 imm =>
    simp only [Form.ty, Option.map_eq_some_iff] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [hv, reg_eq_of_litOf hr hc]
    simp only [HasInt, IExpr.eval_lit]
  | and rs1 rs2 | or rs1 rs2 | sltu rs1 rs2 | slt rs1 rs2 | mulhu rs1 rs2
  | div rs1 rs2 | rem rs1 rs2 | divu rs1 rs2 | remu rs1 rs2 =>
    simp only [Form.ty] at he
    split at he
    · rename_i a b ha hb
      cases he
      rw [hv, reg_eq_of_litOf hr ha, reg_eq_of_litOf hr hb]
      simp only [HasInt, IExpr.eval_lit]
    · cases he
  | any => simp [Form.ty] at he

/-! ### The fresh variable -/

/-- The facts of `wordFacts`, and the type `x`, for the value `v` of `x`. -/
theorem any_sound (ι : Val) (x : Var) (v : Word) :
    HasInt (setVal ι x v.toNat) v (.var x) ∧ ∀ p ∈ wordFacts x, p.holds (setVal ι x v.toNat) := by
  refine ⟨setVal_hasInt ι x v, fun p hp => ?_⟩
  have := v.isLt
  simp only [wordFacts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

theorem lowTy_sound {ι : Val} {u v : Word} {k : Nat} (hk : k ≤ 32) (hv : v.toNat = u.toNat % 2 ^ k)
    {a : Option IExpr} {x : Var} (hu : ∀ e, a = some e → ∀ t : Int, HasInt (setVal ι x t) u e) :
    HasInt (setVal ι x v.toNat) v (lowTy a x k).1 ∧
      ∀ p ∈ (lowTy a x k).2, p.holds (setVal ι x v.toNat) := by
  have hlt : v.toNat < 2 ^ k := by rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt' : (v.toNat : Int) < 2 ^ k := by exact_mod_cast hlt
  cases a with
  | none =>
    refine ⟨setVal_hasInt ι x v, fun p hp => ?_⟩
    simp only [lowTy, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega
  | some a =>
    refine ⟨setVal_hasInt ι x v, fun p hp => ?_⟩
    simp only [lowTy, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [Constr.holds, Constr.eval, setVal, IExpr.eval, IExpr.var, IExpr.lit]
    · simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add]
      omega
    · have hh := hu a rfl v.toNat
      unfold HasInt at hh
      have := dvd_sub_mod (u := u.toNat) (a := a.eval (setVal ι x v.toNat)) hk hh
      rw [← hv] at this
      have hx : setVal ι x (v.toNat : Int) x = v.toNat := by simp [setVal]
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_sub, IExpr.eval_var, hx]
      exact_mod_cast this

/-- `u & c`, for the word `u` of type `a` and the mask `c`. -/
theorem maskTy_sound {ι : Val} {u w v : Word} {c : Nat} (hv : v = u &&& w) (hw : w.toNat = c)
    {a : Option IExpr} {x : Var} (hu : ∀ e, a = some e → ∀ t : Int, HasInt (setVal ι x t) u e) :
    ∃ t : Int, HasInt (setVal ι x t) v (maskTy a x c).1 ∧
      ∀ p ∈ (maskTy a x c).2, p.holds (setVal ι x t) := by
  have hc := w.isLt
  unfold maskTy
  cases hl : lowK c with
  | some k =>
    unfold lowK at hl
    have hk : k ∈ List.range 33 := List.mem_of_find?_eq_some hl
    have hck := List.find?_some hl
    simp only [beq_iff_eq] at hck
    have hk32 : k ≤ 32 := by simp [List.mem_range] at hk; omega
    exact ⟨v.toNat, lowTy_sound hk32 (by rw [hv]; exact and_low_val u w k (by omega)) hu⟩
  | none =>
    cases hh : highK c with
    | none =>
      simp only
      refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
      have hle : v.toNat ≤ c := by rw [hv, ← hw]; exact and_le_right u w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [Constr.holds, Constr.eval, setVal, IExpr.eval, IExpr.var, IExpr.lit] <;> omega
    | some k =>
      cases a with
      | none =>
        simp only
        refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
        have hle : v.toNat ≤ c := by rw [hv, ← hw]; exact and_le_right u w
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          simp [Constr.holds, Constr.eval, setVal, IExpr.eval, IExpr.var, IExpr.lit] <;> omega
      | some a =>
        simp only
        unfold highK at hh
        have hk : k ∈ List.range 33 := List.mem_of_find?_eq_some hh
        have hck := List.find?_some hh
        simp only [beq_iff_eq] at hck
        have hk32 : k ≤ 32 := by simp [List.mem_range] at hk; omega
        have hval : v.toNat = u.toNat - u.toNat % 2 ^ k := by
          rw [hv]; exact and_high_val u w k hk32 (by omega)
        obtain ⟨t, ht⟩ : ∃ t : Nat, t = u.toNat % 2 ^ k := ⟨_, rfl⟩
        have hmod : t < 2 ^ k := by rw [ht]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
        have hmod' : (t : Int) < 2 ^ k := by exact_mod_cast hmod
        have hle : t ≤ u.toNat := by rw [ht]; exact Nat.mod_le _ _
        have hxv : setVal ι x (t : Int) x = t := by simp [setVal]
        have hh := hu a rfl (t : Int)
        refine ⟨(t : Int), ?_, fun p hp => ?_⟩
        · unfold HasInt at hh ⊢
          rw [IExpr.eval_sub, IExpr.eval_var, hxv, hval, ← ht]
          have : ((u.toNat - t : Nat) : Int) = (u.toNat : Int) - (t : Int) := Int.ofNat_sub hle
          rw [this]
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · simp [Constr.holds, Constr.eval, setVal, IExpr.eval, IExpr.var, IExpr.lit]
          · simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add]
            omega
          · unfold HasInt at hh
            have := dvd_sub_mod (u := u.toNat) (a := a.eval (setVal ι x (t : Int))) hk32 hh
            rw [← ht] at this
            simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_sub, IExpr.eval_var, hxv]
            exact_mod_cast this

theorem remuTy_sound {ι : Val} {u w v : Word} {c : Nat} (hv : v = rvRemu u w) (hw : w.toNat = c)
    {a : Option IExpr} {x : Var} (hu : ∀ e, a = some e → ∀ t : Int, HasInt (setVal ι x t) u e) :
    ∃ t : Int, HasInt (setVal ι x t) v (remuTy a x c).1 ∧
      ∀ p ∈ (remuTy a x c).2, p.holds (setVal ι x t) := by
  have hc := w.isLt
  unfold remuTy
  by_cases h0 : c = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨v.toNat, any_sound ι x v⟩
  · simp only [h0, ↓reduceIte]
    have hw0 : w ≠ 0 := fun e => h0 (by rw [← hw, e]; rfl)
    have hval : v.toNat = u.toNat % c := by
      simp only [hv, rvRemu, hw0, ↓reduceIte, BitVec.toNat_umod, hw]
    have hlt : v.toNat < c := by rw [hval]; exact Nat.mod_lt _ (by omega)
    cases hl : lowK (c - 1) with
    | some k =>
      unfold lowK at hl
      have hk : k ∈ List.range 33 := List.mem_of_find?_eq_some hl
      have hck := List.find?_some hl
      simp only [beq_iff_eq] at hck
      have hk32 : k ≤ 32 := by simp [List.mem_range] at hk; omega
      have hpos := Nat.two_pow_pos k
      have : c = 2 ^ k := by omega
      exact ⟨v.toNat, lowTy_sound hk32 (by rw [hval, this]) hu⟩
    | none =>
      simp only
      refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [Constr.holds, Constr.eval, setVal, IExpr.eval, IExpr.var, IExpr.lit] <;> omega

/-! ### The soundness of a form -/

/-- A form's type and facts describe the word it writes, for some value of the fresh variable `x`
    (which the type of no register mentions). -/
private theorem srlByte_sound {ι : Val} {u n : Word} {d k : IExpr}
    (hd : HasInt ι u d) (hk : HasInt ι n k) (hf : (srlByteFact d k).holds ι) :
    (u >>> (n.toNat % 32)).toNat < 256 := by
  simp only [srlByteFact, Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  unfold HasInt at hd hk
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hu := u.isLt
  obtain ⟨hlo, cases, h0, h8, h16, h24⟩ := hf
  simp at h0 h8 h16 h24
  have hn : n.toNat = (k.eval ι).toNat := by omega
  rw [hn]
  rcases cases with he | he | he | he <;> rw [he] <;>
    first
    | change u.toNat / 1 < 256; omega
    | change u.toNat / 256 < 256; omega
    | change u.toNat / 65536 < 256; omega
    | change u.toNat / 16777216 < 256; omega

private theorem boolFacts_sound {ι : Val} {x : Var} {v : Word} (hv : v.toNat ≤ 1) :
    ∀ p ∈ boolFacts x, p.holds (setVal ι x v.toNat) := by
  intro p hp
  simp only [boolFacts, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hv' : (v.toNat : Int) ≤ 1 := by exact_mod_cast hv
  rcases hp with rfl | rfl <;>
    simp [Constr.holds, Constr.eval, setVal, IExpr.eval_var, IExpr.eval_lit, hv']

private theorem sltu255_sound {ι : Val} {x : Var} {u n : Word} {d : IExpr}
    (hu : u.toNat = 255)
    (hd : HasInt (setVal ι x (bool32 (u.ult n)).toNat) n d) :
    (sltu255Fact x d).holds (setVal ι x (bool32 (u.ult n)).toNat) := by
  simp only [sltu255Fact, Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
    IExpr.eval_var, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  unfold HasInt at hd
  by_cases h : u.toNat < n.toNat
  · have hb : u.ult n = true := by simp [BitVec.ult, h]
    simp [hb, bool32] at hd
    simp [hb, bool32, setVal]
    omega
  · have hb : u.ult n = false := by simp [BitVec.ult, h]
    simp [hb, bool32] at hd
    simp [hb, bool32, setVal]
    omega

private theorem predDiv_sound {ι : Val} {x : Var} {u n : Word} {d : IExpr}
    (hu : HasInt (setVal ι x (rvDivu u n).toNat) u ((IExpr.lit (-1)).add d))
    (hn : HasInt (setVal ι x (rvDivu u n).toNat) n d) :
    (predDivFact x d).holds (setVal ι x (rvDivu u n).toNat) := by
  let z := d.eval (setVal ι x (rvDivu u n).toNat)
  by_cases hz : 1 ≤ z ∧ z < 2 ^ 32
  · have hu' := u.isLt
    have hn' := n.isLt
    simp only [HasInt, IExpr.eval_add, IExpr.eval_lit] at hu hn
    unfold z at hz
    have hlt : u.toNat < n.toNat := by omega
    have hne : n ≠ 0 := by intro h; simp [h] at hlt
    have hzero : (rvDivu u n).toNat = 0 := by
      simp only [rvDivu, hne, ite_false, BitVec.toNat_udiv, Nat.div_eq_of_lt hlt]
    simp [predDivFact, Constr.holds, Constr.eval, IExpr.eval_var, IExpr.eval_lit, setVal, hzero]
  · simp only [predDivFact, Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
      IExpr.eval_var, Bool.or_eq_true, decide_eq_true_eq]
    unfold z at hz
    simp
    omega

theorem Form.sound {S : Ty} {s : State} {ι : Val} {x : Var} (hr : RegsFresh S s ι x)
    (hs : ∀ p ∈ S.facts, p.holds ι)
    {form : Form} {v : Word} (hv : form.Writes s v) :
    ∃ t : Int, HasInt (setVal ι x t) v (form.tyx S x).1 ∧
      ∀ p ∈ (form.tyx S x).2, p.holds (setVal ι x t) := by
  have hr' : ∀ t : Int, ∀ r e, S.reg r = some e → HasInt (setVal ι x t) (s.reg r) e :=
    fun t r e h => hr r e h t
  unfold Form.tyx
  cases hy : form.ty S with
  | some e => exact ⟨0, Form.ty_sound (hr' 0) hv hy, by simp⟩
  | none =>
    cases form with
    | srli rs1 sh =>
      dsimp only
      have hb : v.toNat < 2 ^ (32 - sh.toNat) := by
        rw [hv]; exact shr_lt _ _ (by have := sh.isLt; omega)
      have hb' : (v.toNat : Int) < 2 ^ (32 - sh.toNat) := by exact_mod_cast hb
      refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;>
        omega
    | srl rs1 rs2 =>
      dsimp only
      cases hc : litOf (S.reg rs2) with
      | none =>
        by_cases h : hasSrlByteFact S rs1 rs2 = true
        · simp only [h, ite_true]
          have hb : v.toNat < 256 := by
            unfold hasSrlByteFact at h
            split at h
            · rename_i d k hd hk
              have he : setVal ι x (ι x) = ι := by
                funext y
                by_cases hy : y = x <;> simp_all [setVal]
              rw [hv]
              exact srlByte_sound (by simpa only [he] using hr' (ι x) _ _ hd)
                (by simpa only [he] using hr' (ι x) _ _ hk) (hs _ (of_decide_eq_true h))
            · contradiction
          refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval_var, IExpr.eval_lit,
              IExpr.eval_add] <;> omega
        · simp only [h, Bool.false_eq_true, ite_false]
          exact ⟨_, any_sound ι x v⟩
      | some c =>
        have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) hc)
        have hm : (s.reg rs2).toNat % 32 = (c % 32).toNat := by omega
        have hb : v.toNat < 2 ^ (32 - (c % 32).toNat) := by
          rw [hv, hm]; exact shr_lt _ _ (by omega)
        have hb' : (v.toNat : Int) < 2 ^ (32 - (c % 32).toNat) := by exact_mod_cast hb
        refine ⟨v.toNat, setVal_hasInt ι x v, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;>
          omega
    | andi rs1 imm =>
      dsimp only
      have hw := hasInt_lit_toNat (hasInt_signExtend ι imm)
      exact maskTy_sound hv hw (fun e he t => hr' t _ e he)
    | and rs1 rs2 =>
      dsimp only
      cases hc : litOf (S.reg rs2) with
      | some c =>
        have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) hc)
        exact maskTy_sound hv hl (fun e he t => hr' t _ e he)
      | none =>
        cases hc1 : litOf (S.reg rs1) with
        | none => exact ⟨_, any_sound ι x v⟩
        | some c =>
          have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) hc1)
          exact maskTy_sound (u := s.reg rs2) (w := s.reg rs1) (by rw [hv, BitVec.and_comm]) hl
            (fun e he t => hr' t _ e he)
    | remu rs1 rs2 =>
      dsimp only
      cases hc : litOf (S.reg rs2) with
      | none => exact ⟨_, any_sound ι x v⟩
      | some c =>
        have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) hc)
        exact remuTy_sound hv hl (fun e he t => hr' t _ e he)
    | sltu rs1 rs2 =>
      change v = bool32 ((s.reg rs1).ult (s.reg rs2)) at hv
      subst v
      dsimp only
      split
      · rename_i c d hc hd
        split
        · rename_i h255
          refine ⟨_, setVal_hasInt ι x _, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) hc)
            exact sltu255_sound (by rw [hl, h255]; decide) (hr' _ _ _ hd)
          · exact boolFacts_sound (bool32_le _) p hp
        · exact ⟨_, setVal_hasInt ι x _, boolFacts_sound (bool32_le _)⟩
      · exact ⟨_, setVal_hasInt ι x _, boolFacts_sound (bool32_le _)⟩
    | sltiu rs1 imm =>
      change v = bool32 ((s.reg rs1).ult (imm.signExtend 32)) at hv
      subst v
      exact ⟨_, setVal_hasInt ι x _, boolFacts_sound (bool32_le _)⟩
    | slti rs1 imm =>
      change v = bool32 ((s.reg rs1).slt (imm.signExtend 32)) at hv
      subst v
      exact ⟨_, setVal_hasInt ι x _, boolFacts_sound (bool32_le _)⟩
    | slt rs1 rs2 =>
      change v = bool32 ((s.reg rs1).slt (s.reg rs2)) at hv
      subst v
      exact ⟨_, setVal_hasInt ι x _, boolFacts_sound (bool32_le _)⟩
    | addi _ _ => exact ⟨_, any_sound ι x v⟩
    | add _ _ => exact ⟨_, any_sound ι x v⟩
    | slli _ _ => exact ⟨_, any_sound ι x v⟩
    | const _ => exact ⟨_, any_sound ι x v⟩
    | sub _ _ => exact ⟨_, any_sound ι x v⟩
    | sll a b =>
      dsimp only
      split
      · rename_i ha
        have hl := hasInt_lit_toNat (hasInt_of_litOf (hr' 0) ha)
        have hv' : 1 ≤ v.toNat := by
          rw [hv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hl]
          have hk : (s.reg b).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
          simp only [show ((1 : Int) % 2 ^ 32).toNat = 1 by decide, Nat.one_mul]
          rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)]
          exact Nat.two_pow_pos _
        refine ⟨_, (any_sound ι x v).1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · simp [Constr.holds, Constr.eval, IExpr.eval_var, IExpr.eval_lit, setVal]; omega
        · exact (any_sound ι x v).2 p hp
      · split
        · rename_i d hd
          refine ⟨_, (any_sound ι x v).1, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · by_cases he : d.eval (setVal ι x v.toNat) = 1
            · have h := hr' v.toNat _ _ hd
              simp only [HasInt, he] at h
              have hl : (s.reg a).toNat = 1 := by have := (s.reg a).isLt; omega
              have hp : 1 ≤ v.toNat := by
                rw [hv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hl, Nat.one_mul]
                have hk : (s.reg b).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
                rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)]
                exact Nat.two_pow_pos _
              simp [Constr.holds, Constr.eval, IExpr.eval_var, IExpr.eval_lit, setVal, he]; omega
            · simp [Constr.holds, Constr.eval, IExpr.eval_lit, he]
          · exact (any_sound ι x v).2 p hp
        · exact ⟨_, any_sound ι x v⟩
    | divu a b =>
      dsimp only
      split
      · rename_i d hd
        split
        · rename_i ha
          rw [hv]
          refine ⟨_, (any_sound ι x _).1, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact predDiv_sound (hr' _ _ _ ha) (hr' _ _ _ hd)
          · exact (any_sound ι x _).2 p hp
        · exact ⟨_, any_sound ι x v⟩
      · exact ⟨_, any_sound ι x v⟩
    | mul _ _ => exact ⟨_, any_sound ι x v⟩
    | xori _ _ => exact ⟨_, any_sound ι x v⟩
    | or _ _ | ori _ _ | srai _ _ | mulhu _ _ | div _ _ | rem _ _ | any => exact ⟨_, any_sound ι x v⟩

end NoCompiler.RV32
