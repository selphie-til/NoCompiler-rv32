import NoCompiler.RV32.Sound.Load

/-
Stores to a borrowed read-write byte range: an instruction the checker accepts through `storeOk`
writes only bytes the permission lets it write, at an aligned address, so that the machine does not
get stuck on it.

What a store does to the invariant: the memory `Holds` reads is the words of the stack slots and
the available field values. A store into a borrowed range is clear of the stack region (`Sig.Pre`).
Field values carry over when the store misses every field (`store_fields`). The relaxed rule
forgets field values on the outgoing path (`Holds.store_out`).

Stores to the peripheral window (unit U14c): an instruction accepted through `ioStoreOk` is a `sw` of
a word of the window in no block of `ioDeny`, which `InstrOk` allows whatever the permission.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- The store rule: the instruction is allowed by the permission (every byte it writes is in the
    region of a read-write borrowed capability, which `P.wr` holds) and does not fault on
    alignment. -/
theorem store_sound_of_access {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val} {P : Perm}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → x.mode = .rw →
      BytesCap.region ιp x ∈ P.wr)
    {op : StOp} {rs1 : Reg} {off : BitVec 12} {a : IExpr}
    {drop : Bool}
    (ha : S.reg rs1 = some a) (hl : BorrowAccess f ι (a.add (.lit off.toInt)) op.width true drop) :
    (∀ i, i < op.width → ∃ r ∈ P.wr, r.mem (ea s rs1 off + BitVec.ofNat 32 i)) ∧
      aligned (ea s rs1 off) op.width := by
  obtain ⟨⟨b, hb, x, hk, hm, c1, c2, _⟩, halign⟩ := hl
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
  have hw0 : 0 < op.width := by cases op <;> simp [StOp.width]
  have hw : (ea s rs1 off).toNat = ((a.add (.lit off.toInt)).eval ι).toNat := by
    simp only [IExpr.eval_add, IExpr.eval_lit] at hea ⊢
    omega
  simp only [IExpr.eval_add, IExpr.eval_lit] at hw c1 c2
  refine ⟨fun i hi => ?_, ?_⟩
  · refine ⟨_, hP b hb x hk (hm rfl), ?_⟩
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

theorem store_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι ιp : Val} {P : Perm}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x → x.mode = .rw →
      BytesCap.region ιp x ∈ P.wr)
    {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.storeOk S (a.add (.lit off.toInt)) op.width = true) :
    (∀ i, i < op.width → ∃ r ∈ P.wr, r.mem (ea s rs1 off + BitVec.ofNat 32 i)) ∧
      aligned (ea s rs1 off) op.width :=
  store_sound_of_access hs h hι hP ha (storeOk_spec h hl)

/-- Every block of `ioDeny` lies in the address space: its range does not wrap. -/
theorem ioDeny_fits : ∀ r ∈ ioDeny, r.base.toNat + r.size ≤ 2 ^ 32 := by decide

/-- The peripheral store rule (unit U14c): a `sw` whose address is known to be a 4-aligned word of
    the window and apart from every block of `ioDeny` is allowed (`InstrOk`'s window case: all four
    bytes `ioWritable`) and does not fault on alignment. Nothing of the permission is needed. -/
theorem iostore_sound_of_access {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : IoAccess ι (a.add (.lit off.toInt)) op.width true) :
    InstrOk P (.store op rs1 rs2 off) s ∧ aligned (ea s rs1 off) op.width ∧
      ∀ i, i < op.width → ioMem (ea s rs1 off + BitVec.ofNat 32 i) := by
  obtain ⟨hw4, c1, c2, c3, hd⟩ := hl
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add] at c1 c2 c3
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  unfold HasInt at hea
  simp only [IExpr.eval_add, IExpr.eval_lit] at hea
  have hlen := (ea s rs1 off).isLt
  have hw : ((ea s rs1 off).toNat : Int) = a.eval ι + off.toInt := by omega
  have hio : ∀ i, i < 4 → ioMem (ea s rs1 off + BitVec.ofNat 32 i) := by
    intro i hi
    unfold ioMem ioWindow Region.mem
    have hb : (0x60000000 : Word).toNat = 0x60000000 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  refine ⟨Or.inr ⟨hw4, fun i hi => ⟨hio i (hw4 ▸ hi), fun r hr hm => ?_⟩⟩, ?_, hw4 ▸ hio⟩
  · have c := hd rfl r hr
    simp only [Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq, IExpr.eval_lit,
      IExpr.eval_add] at c
    have hfit := ioDeny_fits r hr
    have hbl := r.base.isLt
    have hi4 : i < 4 := hw4 ▸ hi
    unfold Region.mem at hm
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hm
    omega
  · unfold aligned
    rw [hw4]
    omega

theorem iostore_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {a : IExpr}
    (ha : S.reg rs1 = some a) (hl : f.ioStoreOk S (a.add (.lit off.toInt)) op.width = true) :
    InstrOk P (.store op rs1 rs2 off) s ∧ aligned (ea s rs1 off) op.width ∧
      ∀ i, i < op.width → ioMem (ea s rs1 off + BitVec.ofNat 32 i) :=
  iostore_sound_of_access h ha (ioStoreOk_spec h hl)

end NoCompiler.RV32
