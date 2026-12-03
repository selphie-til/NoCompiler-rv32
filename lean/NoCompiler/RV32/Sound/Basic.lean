import NoCompiler.RV32.Sound.Word
import NoCompiler.Typed.Sound.Inv
import NoCompiler.Typed.Sound.Congr

/-
The invariant of a checked RV32 function at a point (`Holds`), and what carries it: the entailment
procedure, fresh variables, register writes, and subtyping along an edge.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### The invariant -/

/-- The type `S` describes state `s` under valuation `ι`; `ι0` is the entry valuation, which the
    protected variables never leave. -/
structure Holds (f : Fn) (ι0 : Val) (S : Ty) (s : State) (ι : Val) : Prop where
  regs : ∀ p ∈ S.regs, HasInt ι (s.reg p.1) p.2
  facts : ∀ p ∈ S.facts, p.holds ι
  prot : ∀ x ∈ f.protectedVars, ι x = ι0 x

namespace Holds
variable {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}

theorem ent (h : Holds f ι0 S s ι) {ψ : Constr} (he : S.ent ψ = true) : ψ.holds ι :=
  STy.ent_sound he (by simpa [Ty.sty, STy.hyps] using h.facts)

/-- `a ≡ b (mod 2^32)`. -/
theorem entEq (h : Holds f ι0 S s ι) {a b : IExpr} (he : S.entEq a b = true) :
    (a.eval ι - b.eval ι) % 2 ^ 32 = 0 := by
  unfold Ty.entEq at he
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

/-- `ι` with `x` set to `v`. -/
def setVal (ι : Val) (x : Var) (v : Int) : Val := fun y => if y = x then v else ι y

/-- The invariant ignores a variable above the type's and below none of the protected ones. -/
theorem Holds.fresh {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    {x : Var} (hx : S.maxVar < x) (hxf : f.fresh ≤ x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (v : Int) : Holds f ι0 S s (setVal ι x v) := by
  refine ⟨fun p hp' => (h.regs p hp').of_eq (Typed.IExpr.eval_congr_max (fun y hy => ?_)),
    fun p hp' => ?_, fun y hy => ?_⟩
  · have := Ty.le_maxVar_reg hp'
    have : y ≠ x := by omega
    simp [setVal, this]
  · exact (Typed.Constr.holds_congr (fun y hy => by
      have := Ty.le_maxVar_fact hp'
      have : y ≠ x := by omega
      simp [setVal, this])).1 (h.facts p hp')
  · have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y hy) hxf)
    simp only [setVal, this, ↓reduceIte]; exact h.prot y hy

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

namespace Holds
variable {f : Fn} {ι0 : Val} {S : Ty} {s s' : State} {ι : Val}

/-- Writing `rd` with a word of type `e`. -/
theorem setReg (h : Holds f ι0 S s ι) (rd : Reg) {e : IExpr} {v : Word} (hv : HasInt ι v e) :
    Holds f ι0 (S.setReg rd e) (s.setReg rd v) ι := by
  by_cases h0 : rd = 0
  · subst h0; simpa [Ty.setReg, State.setReg] using h
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · simp only [Ty.setReg, h0, ↓reduceIte, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with rfl | ⟨hp, hne⟩
    · rw [State.reg_setReg_self s h0]; exact hv
    · rw [State.reg_setReg_ne s hne]; exact h.regs p hp
  · simpa [Ty.setReg, h0] using h.facts
  · simpa [Ty.setReg, h0] using h.prot

theorem addFacts (h : Holds f ι0 S s ι) {ps : List Constr} (hp : ∀ p ∈ ps, p.holds ι) :
    Holds f ι0 (S.addFacts ps) s ι :=
  ⟨h.regs, fun p hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hp p hm
    · exact h.facts p hm, h.prot⟩

/-- The same registers: a state that differs only in its pc. -/
theorem of_regs (h : Holds f ι0 S s ι) (hr : ∀ r, s'.reg r = s.reg r) : Holds f ι0 S s' ι :=
  ⟨fun p hp => by rw [hr]; exact h.regs p hp, h.facts, h.prot⟩

/-- Writing `rd` with an unknown word. -/
theorem setAny (h : Holds f ι0 S s ι) (rd : Reg) {x : Var} {v : Word} (hv : ι x = v.toNat) :
    Holds f ι0 (S.setAny rd x) (s.setReg rd v) ι := by
  refine (h.setReg rd (hasInt_var ι v x hv)).addFacts ?_
  have := v.isLt
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

end Holds

/-! ### Subtyping and edges -/

theorem sub_sound {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {θ : Subst} (hθ : ∀ p ∈ θ, p.1 ∉ f.protectedVars)
    (hsub : S.sub θ S' = true) : Holds f ι0 S' s (IExpr.upd ι θ) := by
  unfold Ty.sub at hsub
  simp only [Bool.and_eq_true, List.all_eq_true] at hsub
  obtain ⟨hf, hr⟩ := hsub
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · have := hr p hp
    split at this
    · rename_i e he
      exact (h.reg he).congr' (by have := h.entEq this; simpa using this)
    · cases this
  · have := h.ent (hf p hp)
    simpa [Constr.holds] using this
  · rw [Typed.upd_of_not_mem (fun p hp e => hθ p hp (e ▸ hx))]; exact h.prot x hx

theorem edgeOk_sound {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {k : Option Nat} {k' : Nat} {θ : Subst}
    (he : f.edgeOk k S S' k' θ = true) :
    k' < f.size ∧ (∀ k₀, k = some k₀ → k₀ < k') ∧ Holds f ι0 S' s (IExpr.upd ι θ) := by
  unfold Fn.edgeOk at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨hk', hfw⟩, hθ⟩, hsub⟩ := he
  refine ⟨hk', fun k₀ hk₀ => ?_, sub_sound h (fun p hp => ?_) hsub⟩
  · subst hk₀; simpa using hfw
  · have := hθ p hp
    simpa using this

theorem edge_sound {f : Fn} {S : Ty} {k : Option Nat} {k' : Nat}
    (he : f.edge k S k' = true) : ∃ S' θ, f.tyAt k' = some S' ∧ f.edgeOk k S S' k' θ = true := by
  unfold Fn.edge at he
  split at he
  · cases he
  · rename_i S' hS'
    exact ⟨S', _, hS', he⟩

end NoCompiler.RV32
