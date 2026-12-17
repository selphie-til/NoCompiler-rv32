import NoCompiler.RV32.Check

/-
Words and `int(e)` on RV32: how the machine's operations act on the residues modulo 2^32 that
value types speak about, and the lengths and addresses of the instruction stream.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Val)

theorem c32 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := rfl

theorem HasInt.congr' {ι ι' : Val} {w : Word} {e e' : IExpr} (h : HasInt ι w e)
    (he : (e.eval ι - e'.eval ι') % 2 ^ 32 = 0) : HasInt ι' w e' := by
  unfold HasInt at *; omega

theorem HasInt.of_eq {ι ι' : Val} {w : Word} {e e' : IExpr} (h : HasInt ι w e)
    (he : e.eval ι = e'.eval ι') : HasInt ι' w e' := by
  unfold HasInt at *; omega

theorem HasInt.word_eq {ι : Val} {w w' : Word} {e : IExpr} (h : HasInt ι w e) (h' : HasInt ι w' e) :
    w = w' := by
  unfold HasInt at *
  have := w.isLt; have := w'.isLt
  apply BitVec.eq_of_toNat_eq
  omega

theorem hasInt_var (ι : Val) (w : Word) (x : Nat) (h : ι x = w.toNat) : HasInt ι w (.var x) := by
  simp [HasInt, h]

theorem hasInt_add {ι : Val} {a b : Word} {e1 e2 : IExpr} (h1 : HasInt ι a e1) (h2 : HasInt ι b e2) :
    HasInt ι (a + b) (e1.add e2) := by
  unfold HasInt at *
  rw [BitVec.toNat_add, IExpr.eval_add]
  omega

theorem hasInt_shl {ι : Val} {a : Word} {e : IExpr} (h : HasInt ι a e) (n : Nat) :
    HasInt ι (a <<< n) (e.smul (2 ^ n)) := by
  unfold HasInt at *
  rw [BitVec.toNat_shiftLeft, IExpr.eval_smul, Nat.shiftLeft_eq]
  rw [Int.natCast_emod, Int.natCast_mul, c32, Int.natCast_pow,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _),
    Int.mul_emod, h, ← Int.mul_emod, Int.mul_comm]
  rfl

/-- The sign-extended immediate is its signed value. -/
theorem hasInt_signExtend (ι : Val) (x : BitVec 12) :
    HasInt ι (x.signExtend 32) (.lit x.toInt) := by
  unfold HasInt
  rw [IExpr.eval_lit, ← BitVec.toInt_signExtend_of_le (v := 32) (by decide), BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem hasInt_zero (ι : Val) : HasInt ι 0 (.lit 0) := by simp [HasInt]

/-! ### The instruction stream -/

/-- A decoded instruction is 2 or 4 bytes long. -/
theorem decodeAt_len {lo : Half} {hi : Option Half} {d : Decoded} (h : decodeAt lo hi = some d) :
    d.len = 2 ∨ d.len = 4 := by
  unfold decodeAt at h
  split at h
  · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl rfl
  · split at h
    · cases h
    · obtain ⟨hi', -, hb⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact .inr rfl

theorem Seg.fetch_len {g : Seg} {pc : Word} {d : Decoded} (h : g.fetch pc = some d) :
    d.len = 2 ∨ d.len = 4 := by
  unfold Seg.fetch at h
  dsimp only at h
  split at h
  · obtain ⟨lo, -, hd⟩ := Option.bind_eq_some_iff.1 h
    exact decodeAt_len hd
  · cases h

theorem fetch_len {c : Code} {pc : Word} {d : Decoded} (h : c.fetch pc = some d) :
    d.len = 2 ∨ d.len = 4 := by
  obtain ⟨g, -, hf⟩ := List.exists_of_findSome?_eq_some h
  exact Seg.fetch_len hf

namespace Fn
variable {f : Fn}

@[simp] theorem pcOf_start : f.pcOf f.start = f.entry := by
  unfold Fn.pcOf Fn.origin
  bv_omega

theorem pcOf_len (k : Nat) {len : Nat} (h : len = 2 ∨ len = 4) :
    f.pcOf k + BitVec.ofNat 32 len = f.pcOf (k + len / 2) := by
  unfold Fn.pcOf
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

theorem pcOf_aligned (hst : f.entry.toNat % 2 = 0) (k : Nat) : aligned (f.pcOf k) 2 := by
  unfold aligned Fn.pcOf Fn.origin
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem target_sound {k j : Nat} {off : Word} (h : f.target k off = some j) :
    f.pcOf k + off = f.pcOf j ∧ j < f.size := by
  unfold Fn.target at h
  dsimp only at h
  split at h
  · cases h; rename_i hc; exact ⟨hc.1.symm, hc.2⟩
  · cases h

theorem pcOf_mem_of_not_romFrame (hr : f.romFrame = false) (hf : f.linkedFill = false)
    (hsz : 2 * f.size < 2 ^ 32) {k : Nat} (hk : k < f.size) :
    Dom.mem f.dom (f.pcOf k) := by
  have e : (f.pcOf k - f.origin).toNat = 2 * k := by
    unfold Fn.pcOf
    rw [show f.origin + BitVec.ofNat 32 (2 * k) - f.origin = BitVec.ofNat 32 (2 * k) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Fn.dom, hr, hf, Bool.false_eq_true, ↓reduceIte, Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, decide_eq_true_eq, e]
  omega

end Fn

end NoCompiler.RV32
