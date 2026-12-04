import NoCompiler.RV32.Sound.Load

/-
Stores to a borrowed read-write byte range: an instruction the checker accepts through `storeOk`
writes only bytes the permission lets it write, at an aligned address, so that the machine does not
get stuck on it.

What a store does to the invariant: nothing. `Holds` speaks of registers, facts and protected
variables, and a store changes none of them (it changes the memory and the pc). A borrowed range has
no fields (`borrowOk`), so its validity (`Cap.valid`, `cap_valid_iff`) does not read the memory
either, and the loads' results are unknown words whatever the memory holds. That is the fieldless
route of the AArch64 checker (A64/Sound/Store.lean), and why no `Holds.mem` is needed
(phase5-widening-design.md, U7).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- The store rule: the instruction is allowed by the permission (every byte it writes is in the
    region of a read-write borrowed capability, which `P.wr` holds) and does not fault on
    alignment. -/
theorem store_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val} {P : Perm}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → x.mode = .rw →
      BytesCap.region ιp x ∈ P.wr)
    {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.storeOk S (a.add (.lit off.toInt)) op.width = true) :
    (∀ i, i < op.width → ∃ r ∈ P.wr, r.mem (ea s rs1 off + BitVec.ofNat 32 i)) ∧
      aligned (ea s rs1 off) op.width := by
  unfold Fn.storeOk at hl
  simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨b, hb, hcov⟩, halign⟩ := hl
  obtain ⟨hg, x, hk, hh, hf, -, hbv, hlv⟩ := cap_shape hs hb
  rw [hk] at hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨hm, h1⟩, h2⟩ := hcov
  have c1 := h.ent h1
  have c2 := h.ent h2
  have hmem : ∀ p, p ∈ Fn.capFactsOf b → p ∈ f.globFacts := fun p hp =>
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, hb, hp⟩)
  have g1 := h.glob _ (hmem (.le (.lit 0) x.base) (by simp [Fn.capFactsOf, hk]))
  have g2 := h.glob _ (hmem (.le (x.base.add x.len) (.lit (2 ^ 32))) (by simp [Fn.capFactsOf, hk]))
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2 g1 g2
  have eb : x.base.eval ι = x.base.eval ιp := eval_params hbv hι
  have el : x.len.eval ι = x.len.eval ιp := eval_params hlv hι
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  unfold HasInt at hea
  have hlen := (ea s rs1 off).isLt
  have hw0 : 0 < op.width := by cases op <;> simp [StOp.width]
  have hw : (ea s rs1 off).toNat = ((a.add (.lit off.toInt)).eval ι).toNat := by
    simp only [IExpr.eval_add, IExpr.eval_lit] at hea ⊢
    omega
  simp only [IExpr.eval_add, IExpr.eval_lit] at hw c1 c2
  refine ⟨fun i hi => ?_, ?_⟩
  · refine ⟨_, hP b hb x hk hm, ?_⟩
    exact mem_region (L := x.len.eval ιp) (by omega) (by omega) (by omega) (by omega) hw
  · rcases halign with h1 | h1
    · unfold aligned; rw [h1]; exact Nat.mod_one _
    · have c3 := h.ent h1
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at c3
      unfold aligned
      rw [hw]
      have e : (((a.eval ι + off.toInt).toNat : Nat) : Int) = a.eval ι + off.toInt := by omega
      have : (((a.eval ι + off.toInt).toNat % op.width : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, e]; exact c3
      exact_mod_cast this

end NoCompiler.RV32
