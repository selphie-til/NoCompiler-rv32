import NoCompiler.RV32.Sound.Entry
import NoCompiler.RV32.Sound.Access

/-
Loads from a borrowed read-only byte range: an instruction the checker accepts through `loadOk`
reads only bytes the permission allows, at an aligned address, so that the machine does not get
stuck on it. Loads from the peripheral window (unit U14b): an instruction accepted through
`ioLoadOk` is a `lw` of a word of the window, which `InstrOk` allows whatever the permission.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- Every byte of `w` bytes at `E` lies in the range `[B, B + L)`, so in the region of the
    capability, in the machine's words. -/
theorem mem_region {a : Word} {B E L : Int} {i : Nat} (hB : 0 ≤ B) (hBE : B ≤ E)
    (hE : E + i < B + L) (hBL : B + L ≤ 2 ^ 32) (ha : a.toNat = E.toNat) :
    (Region.mk (BitVec.ofInt 32 B) L.toNat).mem (a + BitVec.ofNat 32 i) := by
  unfold Region.mem
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, ha]
  omega

/-- The load rule: the instruction is allowed by the permission and does not fault on alignment.
    A borrowed range is readable whether it is read-only or read-write (`hP`). -/
theorem load_sound_of_access {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val} {P : Perm}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → BytesCap.region ιp x ∈ P.rd ++ P.wr)
    {op : LdOp} {rd rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : BorrowAccess f ι (a.add (.lit off.toInt)) op.width false) :
    InstrOk P (.load op rd rs1 off) s ∧ aligned (ea s rs1 off) op.width := by
  obtain ⟨⟨b, hb, x, hk, _, c1, c2, _⟩, halign⟩ := hl
  obtain ⟨_, x', hk', _, _, _, hbv, hlv⟩ := cap_shape hs hb
  rw [hk] at hk'
  cases hk'
  have hmem : ∀ p, p ∈ Fn.capFactsOf b → p ∈ f.globFacts := fun p hp =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hp⟩))
  have g1 := h.glob _ (hmem (.le (.lit 0) x.base) (by simp [Fn.capFactsOf, hk]))
  have g2 := h.glob _ (hmem (.le (x.base.add x.len) (.lit (2 ^ 32))) (by simp [Fn.capFactsOf, hk]))
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2 g1 g2
  have eb : x.base.eval ι = x.base.eval ιp := eval_params hbv hι
  have el : x.len.eval ι = x.len.eval ιp := eval_params hlv hι
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  unfold HasInt at hea
  have hlen := (ea s rs1 off).isLt
  have hw0 : 0 < op.width := by cases op <;> simp [LdOp.width]
  have hw : (ea s rs1 off).toNat = ((a.add (.lit off.toInt)).eval ι).toNat := by
    simp only [IExpr.eval_add, IExpr.eval_lit] at hea ⊢
    omega
  simp only [IExpr.eval_add, IExpr.eval_lit] at hw c1 c2
  refine ⟨Or.inl fun i hi => ?_, ?_⟩
  · refine Or.inl ⟨_, hP b hb x hk, ?_⟩
    exact mem_region (L := x.len.eval ιp) (by omega) (by omega) (by omega) (by omega) hw
  · rcases halign with h1 | h1
    · unfold aligned; rw [h1]; exact Nat.mod_one _
    · have c3 := h1
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at c3
      unfold aligned
      rw [hw]
      have e : (((a.eval ι + off.toInt).toNat : Nat) : Int) = a.eval ι + off.toInt := by omega
      have : (((a.eval ι + off.toInt).toNat % op.width : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, e]; exact c3
      exact_mod_cast this

theorem load_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val} {P : Perm}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → BytesCap.region ιp x ∈ P.rd ++ P.wr)
    {op : LdOp} {rd rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.loadOk S (a.add (.lit off.toInt)) op.width = true) :
    InstrOk P (.load op rd rs1 off) s ∧ aligned (ea s rs1 off) op.width :=
  load_sound_of_access hs h hι hP ha (loadOk_spec h hl)

/-- The peripheral load rule (unit U14b): a `lw` whose address is known to be a 4-aligned word of
    `[0x60000000, 0x600D0000)` is allowed (`InstrOk`'s window case, all four bytes in `ioWindow`)
    and does not fault on alignment. Nothing of the permission is needed. -/
theorem ioload_sound_of_access {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {op : LdOp} {rd rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : IoAccess ι (a.add (.lit off.toInt)) op.width false) :
    InstrOk P (.load op rd rs1 off) s ∧ aligned (ea s rs1 off) op.width := by
  obtain ⟨hw4, c1, c2, c3, _⟩ := hl
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2 c3
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  unfold HasInt at hea
  simp only [IExpr.eval_add, IExpr.eval_lit] at hea
  have hlen := (ea s rs1 off).isLt
  have hw : ((ea s rs1 off).toNat : Int) = a.eval ι + off.toInt := by omega
  refine ⟨Or.inr ⟨hw4, fun i hi => ?_⟩, ?_⟩
  · unfold ioMem ioWindow Region.mem
    have hb : (0x60000000 : Word).toNat = 0x60000000 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  · unfold aligned
    rw [hw4]
    omega

theorem ioload_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {op : LdOp} {rd rs1 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.ioLoadOk S (a.add (.lit off.toInt)) op.width = true) :
    InstrOk P (.load op rd rs1 off) s ∧ aligned (ea s rs1 off) op.width :=
  ioload_sound_of_access h ha (ioLoadOk_spec h hl)

end NoCompiler.RV32
