import NoCompiler.RV32.Sound.Load
import NoCompiler.RV32.Sound.Store
import NoCompiler.RV32.Adequacy

/-
The stack frame (unit U8): what the rules of `Fn.stackOk`, `Fn.slotsAfter` and `Fn.slotTy` give
the proof. A load or store the checker accepts through `stackOk` lies in the stack region, not
below the current sp (so `Perm.stackAt` allows it, `Step` does not get stuck on it) and aligned;
a 4-byte store at `sp₀ + c` makes the word at that address `int(v)`, a store that misses the
bytes of a slot leaves the slot as it was, and so does a store into a borrowed range, which
(`Sig.Pre`) is clear of the stack region.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### Words and bytes -/

theorem toNat_add_ofNat (a : Word) (i : Nat) (h : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A store that misses the 4 bytes of a word leaves the word as it was. -/
theorem read32_writeLE_of_apart {m : Word → Byte} {b a : Word} {v w : Nat}
    (h : ∀ i, i < 4 → ∀ j, j < w → b + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j) :
    read32 (writeLE m a v w) b = read32 m b := by
  unfold read32
  congr 1
  exact readLE_congr _ _ 4 b (fun i hi => writeLE_frame m v w a _ (fun j hj => h i hi j hj))

/-- A store of a word at `a` reads back as the word stored. -/
theorem read32_writeLE_self (m : Word → Byte) (a : Word) (v : Word) :
    read32 (writeLE m a v.toNat 4) a = v := by
  have h1 : a + 1 ≠ a := by bv_omega
  have h2 : a + 1 + 1 ≠ a := by bv_omega
  have h3 : a + 1 + 1 ≠ a + 1 := by bv_omega
  have h4 : a + 1 + 1 + 1 ≠ a := by bv_omega
  have h5 : a + 1 + 1 + 1 ≠ a + 1 := by bv_omega
  have h6 : a + 1 + 1 + 1 ≠ a + 1 + 1 := by bv_omega
  unfold read32
  simp only [readLE, writeLE, h1, h2, h3, h4, h5, h6, ite_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### sp₀ and offsets -/

theorem sum_terms_on {ι : Val} {x : Var} :
    ∀ (ts : List (Int × Var)), ts.all (fun t => t.2 == x) = true →
      (ts.map fun t => t.1 * ι t.2).sum = (ts.map (·.1)).sum * ι x
  | [], _ => by simp
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.sum_cons, h.1]
    rw [sum_terms_on ts h.2, Int.add_mul]

/-- An expression `offOf` reads as `sp₀ + c` is the value of sp₀'s variable plus `c`. -/
theorem offOf_sound {f : Fn} {e : IExpr} {c : Int} (h : f.offOf e = some c) (ι : Val) :
    ∃ x, f.spVar = some x ∧ e.eval ι = ι x + c := by
  unfold Fn.offOf at h
  cases hx : f.spVar with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases h
      refine ⟨x, rfl, ?_⟩
      simp only [IExpr.eval]
      rw [sum_terms_on _ hc.1, hc.2]; omega
    · cases h

/-- What `Fn.spFacts` says of the entry sp's variable holds: `Entry` and `Sig.Pre` give it. -/
theorem spFacts_holds {f : Fn} {ι : Val} {s0 : State}
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat) :
    ∀ p ∈ f.spFacts, p.holds ι := by
  intro p hp
  unfold Fn.spFacts at hp
  cases hx : f.spVar with
  | none => rw [hx] at hp; simp at hp
  | some x =>
    rw [hx] at hp
    have h0 := hsp x hx
    have hlt := (s0.reg Reg.sp).isLt
    unfold aligned at hal
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq, IExpr.eval_lit,
        IExpr.eval_add, IExpr.eval_var] <;> omega

/-- The bytes of a `w`-byte access at `a`, between the bottom of the stack region and sp₀, are in
    the stack region. -/
theorem stackRegion_mem {s0 : State} {n : Nat} {a : Word} {i : Nat}
    (hn : n ≤ (s0.reg Reg.sp).toNat) (h1 : (s0.reg Reg.sp).toNat - n ≤ a.toNat)
    (h2 : a.toNat + i < (s0.reg Reg.sp).toNat) :
    (Spec.stackRegion s0 n).mem (a + BitVec.ofNat 32 i) := by
  have hsp := (s0.reg Reg.sp).isLt
  have ha := a.isLt
  simp only [Spec.stackRegion, Region.mem]
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The stack rule.** An access the checker accepts through `stackOk` is at the address `e`
    of its type, in `[sp₀ − stack, sp₀)`, not below the current sp, and aligned to its width. -/
theorem stack_access {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι : Val} {a : Word} {e : IExpr}
    {w : Nat} (h : Holds f ι0 S s ι) (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (ha : HasInt ι a e) (hw0 : 0 < w) (hc : f.stackOk S e w = true) :
    ∃ x, f.spVar = some x ∧ a.toNat = e.eval ι ∧ ι x - f.sig.stack ≤ e.eval ι ∧
      e.eval ι + w ≤ ι x ∧
      (∀ i, i < w → (Spec.stackRegion s0 f.sig.stack).mem (a + BitVec.ofNat 32 i) ∧
        (s.reg Reg.sp).toNat ≤ (a + BitVec.ofNat 32 i).toNat) ∧
      (w = 1 ∨ a.toNat % w = 0) := by
  cases hx : f.spVar with
  | none => simp [Fn.stackOk, hx] at hc
  | some x =>
    cases hr : S.reg Reg.sp with
    | none => simp [Fn.stackOk, hx, hr] at hc
    | some es =>
      simp only [Fn.stackOk, hx, hr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      have h' := h.addFacts (ps := f.spFacts) (spFacts_holds hsp hal hstk)
      have g1 := h'.ent c1
      have g2 := h'.ent c2
      have g3 := h'.ent c3
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit,
        IExpr.eval_var] at g1 g2 g3
      have hx0 := hsp x hx
      have hlt := (s0.reg Reg.sp).isLt
      have hsr := h.reg hr
      unfold HasInt at hsr ha
      have hsl := (s.reg Reg.sp).isLt
      have hal' : a.toNat = e.eval ι := by
        have := a.isLt
        omega
      have hspn : (s.reg Reg.sp).toNat = es.eval ι := by omega
      refine ⟨x, rfl, hal', by omega, by omega, fun i hi => ?_, ?_⟩
      · have hn : f.sig.stack ≤ (s0.reg Reg.sp).toNat := hstk
        have e1 : (a + BitVec.ofNat 32 i).toNat = a.toNat + i :=
          toNat_add_ofNat a i (by omega)
        refine ⟨stackRegion_mem hn (by omega) (by omega), ?_⟩
        rw [e1]; omega
      · rcases c4 with c4 | c4
        · exact Or.inl c4
        · right
          have g4 := h'.ent c4
          simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at g4
          have : ((a.toNat % w : Nat) : Int) = 0 := by
            rw [Int.natCast_emod, hal']; exact g4
          exact_mod_cast this

/-! ### A store and the slots -/

/-- The writable regions of the signature's permission are clear of the stack region: the
    precondition separates every capability from it. -/
theorem wr_clear {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : State}
    (hpre : Sig.Pre f.sig T ιp F s0) :
    ∀ r ∈ ((Sig.spec f.sig T).perm (ιp, F) s0).wr, ∀ x, r.mem x →
      ¬ (Spec.stackRegion s0 f.sig.stack).mem x := by
  intro r hr x hm
  obtain ⟨-, -, -, -, hdis, -⟩ := hpre
  change r ∈ Sig.writeRegions f.sig ιp F at hr
  obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
  exact hdis c (List.mem_filter.1 hc).1 x ⟨r, hrc, hm⟩

/-- The stack region misses the peripheral window and the shared regions of the signature's
    permission (unit U15a): the precondition separates the stack region from the window and from every
    capability, and a shared region is the region of a capability. -/
theorem stk_clear {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : State}
    (hpre : Sig.Pre f.sig T ιp F s0) :
    ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x →
      ¬ ioMem x ∧ ¬ ((Sig.spec f.sig T).perm (ιp, F) s0).shMem x := by
  intro x hx
  obtain ⟨-, -, -, -, hdis, -, -, hio⟩ := hpre
  refine ⟨hio x hx, fun ⟨r, hr, hm⟩ => ?_⟩
  change r ∈ Sig.sharedRegions f.sig ιp F at hr
  obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
  exact hdis c (List.mem_filter.1 hc).1 x ⟨r, hrc, hm⟩ hx

/-- The shared regions of the signature's permission miss the peripheral window: the precondition
    keeps every capability off it. -/
theorem sh_clear_io {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : State}
    (hpre : Sig.Pre f.sig T ιp F s0) :
    ∀ x, ((Sig.spec f.sig T).perm (ιp, F) s0).shMem x → ¬ ioMem x := by
  intro x ⟨r, hr, hm⟩
  obtain ⟨-, -, -, -, -, -, hcio, -⟩ := hpre
  change r ∈ Sig.sharedRegions f.sig ιp F at hr
  obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
  exact hcio c (List.mem_filter.1 hc).1 x ⟨r, hrc, hm⟩

theorem ofInt_toNat {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 32) : (BitVec.ofInt 32 z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt]
  omega

/-- The bytes of the slot at `sp₀ + c` (in the invariant's range) are in the stack region. -/
theorem slot_mem {f : Fn} {s0 : State} {ι : Val} {x : Var} {c : Int}
    (hx : ι x = (s0.reg Reg.sp).toNat) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (h1 : -(f.sig.stack : Int) ≤ c) (h2 : c + 4 ≤ 0) {i : Nat} (hi : i < 4) :
    (Spec.stackRegion s0 f.sig.stack).mem (BitVec.ofInt 32 (ι x + c) + BitVec.ofNat 32 i) ∧
      (BitVec.ofInt 32 (ι x + c) + BitVec.ofNat 32 i).toNat = ι x + c + i := by
  have hlt := (s0.reg Reg.sp).isLt
  have e0 : (BitVec.ofInt 32 (ι x + c)).toNat = (ι x + c).toNat :=
    ofInt_toNat (by omega) (by omega)
  refine ⟨stackRegion_mem (a := BitVec.ofInt 32 (ι x + c)) (i := i) (by omega)
    (by rw [e0]; omega) (by rw [e0]; omega), ?_⟩
  rw [toNat_add_ofNat _ _ (by rw [e0]; omega), e0]
  omega

/-- (unit U18a) The fields hold in a memory that agrees, on their bytes, with one where they hold. -/
theorem Fn.FieldsHold.frame {f : Fn} {ι : Val} {m m' : Word → Byte} (h : f.FieldsHold ι m)
    (hm : ∀ y, f.FieldByte ι y → m' y = m y) : f.FieldsHold ι m' := by
  intro b hb x hk fl hfl
  have e : read32 m' (fieldAddr ι x fl) = read32 m (fieldAddr ι x fl) := by
    unfold read32
    congr 1
    exact readLE_congr _ _ 4 _ (fun i hi => hm _ ⟨b, hb, x, hk, fl, hfl, i, hi, rfl⟩)
  rw [e]
  exact h b hb x hk fl hfl

/-- (unit U18a) A store that misses every byte of the fields keeps them. -/
theorem Fn.FieldsHold.write {f : Fn} {ι : Val} {m : Word → Byte} (h : f.FieldsHold ι m)
    {a : Word} {v w : Nat} (hw : ∀ j, j < w → ¬ f.FieldByte ι (a + BitVec.ofNat 32 j)) :
    f.FieldsHold ι (writeLE m a v w) :=
  h.frame fun y hy => writeLE_frame m v w a y (fun j hj e => hw j hj (e ▸ hy))

/-- The bytes a step may havoc (`Perm.Havoc`) are not those of a slot or (unit U18a) of a field: the
    memory of `s'` is the memory of `s₁` where the slots and the fields are, so the invariant carries
    over. The registers are `s₁`'s. -/
theorem Holds.havoc {f : Fn} {ι0 : Val} {S : Ty} {s s₁ s' : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s₁ ι) (hh : P.Havoc s s₁ s')
    (hs : ∀ p ∈ S.slots, ∀ x, f.spVar = some x → ∀ i, i < 4 →
      ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) (BitVec.ofInt 32 (ι x + p.1) + BitVec.ofNat 32 i) ∧
      ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) (BitVec.ofInt 32 (ι x + p.1) + BitVec.ofNat 32 i) ∧
      ¬ ioMem (BitVec.ofInt 32 (ι x + p.1) + BitVec.ofNat 32 i) ∧
      ¬ P.shMem (BitVec.ofInt 32 (ι x + p.1) + BitVec.ofNat 32 i))
    (hf : ∀ y, f.FieldByte ι0 y → ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) y ∧
      ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) y ∧ ¬ ioMem y ∧ ¬ P.shMem y) :
    Holds f ι0 S s' ι := by
  have hr : ∀ r, s'.reg r = s₁.reg r := fun r => by simp only [State.reg, hh.regs]
  refine ⟨fun p hp => by rw [hr]; exact h.regs p hp, h.facts, h.glob, h.prot,
    fun p hp x hx => ?_, fun x hx => by rw [hr]; exact h.spLe x hx,
    fun p hp x hx => by rw [hr]; exact h.slotsAbove p hp x hx,
    h.fields.frame fun y hy => hh.mem y (hf y hy).1 (hf y hy).2.1 (hf y hy).2.2.1 (hf y hy).2.2.2⟩
  obtain ⟨r1, r2, r3⟩ := h.slots p hp x hx
  refine ⟨r1, r2, ?_⟩
  have : read32 s'.mem (BitVec.ofInt 32 (ι x + p.1)) = read32 s₁.mem (BitVec.ofInt 32 (ι x + p.1)) := by
    unfold read32
    congr 1
    exact readLE_congr _ _ 4 _ (fun i hi =>
      hh.mem _ (hs p hp x hx i hi).1 (hs p hp x hx i hi).2.1 (hs p hp x hx i hi).2.2.1
        (hs p hp x hx i hi).2.2.2)
  rw [this]
  exact r3

/-- A step that leaves sp where it was keeps the invariant whatever the havoc does to the peripheral
    window (unit U14a) and the shared regions (unit U15a), when the stack region misses both (`Sig.Pre`):
    the slots are in the stack region. `sp₀` is the entry sp, the value of the entry sp's variable
    under the entry valuation. -/
theorem Holds.havoc_io {f : Fn} {ι0 : Val} {S : Ty} {s s₁ s' s0 : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s₁ ι) (hh : P.Havoc s s₁ s') (hsp1 : s₁.reg Reg.sp = s.reg Reg.sp)
    (hsp : ∀ x, f.spVar = some x → ι0 x = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x ∧ ¬ P.shMem x)
    (hfc : f.FieldsClear ι0 s0 P) :
    Holds f ι0 S s' ι :=
  h.havoc hh (fun p hp x hx i hi =>
    have ⟨r1, r2, _⟩ := h.slots p hp x hx
    have hm := hio _ (slot_mem ((h.prot x (spVar_protected hx)).trans (hsp x hx)) hstk r1 r2 hi).1
    ⟨fun hl => hl.2 (by rw [hsp1]; exact hl.1), fun hg => hg.1 (by rw [← hsp1]; exact hg.2), hm.1, hm.2⟩)
    (fun y hy => ⟨fun hl => hl.2 (by rw [hsp1]; exact hl.1), fun hg => hg.1 (by rw [← hsp1]; exact hg.2),
      (hfc y hy).2.1, (hfc y hy).2.2⟩)

/-- A store outside the stack region keeps the invariant (the slots are in the stack region). -/
theorem Holds.store_out {f : Fn} {ι0 : Val} {S : Ty} {s s' s0 : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat) (hr : ∀ r, s'.reg r = s.reg r)
    {a : Word} {v w : Nat} (hm : s'.mem = writeLE s.mem a v w)
    (hw : ∀ j, j < w → ¬ (Spec.stackRegion s0 f.sig.stack).mem (a + BitVec.ofNat 32 j))
    (hwf : ∀ j, j < w → ¬ f.FieldByte ι0 (a + BitVec.ofNat 32 j)) :
    Holds f ι0 S s' ι := by
  refine ⟨fun p hp => by rw [hr]; exact h.regs p hp, h.facts, h.glob, h.prot,
    fun p hp x hx => ?_, fun x hx => by rw [hr]; exact h.spLe x hx,
    fun p hp x hx => by rw [hr]; exact h.slotsAbove p hp x hx, by rw [hm]; exact h.fields.write hwf⟩
  obtain ⟨r1, r2, r3⟩ := h.slots p hp x hx
  refine ⟨r1, r2, ?_⟩
  rw [hm, read32_writeLE_of_apart]
  · exact r3
  · intro i hi j hj he
    exact hw j hj (he ▸ (slot_mem (hsp x hx) hstk r1 r2 hi).1)

/-- The 4-byte slots after a store in the stack hold. -/
theorem Holds.store_stack {f : Fn} {ι0 : Val} {S : Ty} {s s' s0 : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat) (hr : ∀ r, s'.reg r = s.reg r)
    {a : Word} {e : IExpr} {w : Nat} {rs2 : Reg} (hm : s'.mem = writeLE s.mem a (s.reg rs2).toNat w)
    (hw0 : 0 < w) (x0 : Var) (hx0 : f.spVar = some x0) (hae : a.toNat = e.eval ι)
    (hlo : ι x0 - f.sig.stack ≤ e.eval ι) (hhi : e.eval ι + w ≤ ι x0)
    (hge : (s.reg Reg.sp).toNat ≤ a.toNat)
    (hwf : ∀ j, j < w → ¬ f.FieldByte ι0 (a + BitVec.ofNat 32 j)) :
    Holds f ι0 { S with slots := f.slotsAfter S e w (S.reg rs2) } s' ι := by
  have habove : ∀ p ∈ f.slotsAfter S e w (S.reg rs2), ∀ x, f.spVar = some x →
      ((s'.reg Reg.sp).toNat : Int) ≤ ι x + p.1 := by
    intro p hp x hx
    -- the slots after the store are at or above sp
    have hxx : x = x0 := by rw [hx0] at hx; exact (Option.some.inj hx).symm
    subst hxx
    unfold Fn.slotsAfter at hp
    cases hoff : f.offOf e with
    | none => rw [hoff] at hp; simp at hp
    | some c =>
      rw [hoff] at hp
      obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
      have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
      subst hx'x
      have hkeep : ∀ q ∈ S.slots, ((s'.reg Reg.sp).toNat : Int) ≤ ι x' + q.1 := fun q hq => by
        rw [hr]; exact h.slotsAbove q hq x' hx
      have hnew : ((s'.reg Reg.sp).toNat : Int) ≤ ι x' + c := by rw [hr]; omega
      simp only at hp
      cases hv : S.reg rs2 with
      | none =>
        rw [hv] at hp
        simp only at hp
        exact hkeep p (List.mem_filter.1 hp).1
      | some v =>
        rw [hv] at hp
        simp only at hp
        by_cases hw4 : w = 4
        · subst hw4
          simp only [↓reduceIte] at hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hnew
          · exact hkeep p (List.mem_filter.1 hp).1
        · simp only [hw4, ↓reduceIte] at hp
          exact hkeep p (List.mem_filter.1 hp).1
  refine ⟨fun p hp => by rw [hr]; exact h.regs p hp, h.facts, h.glob, h.prot,
    fun p hp x hx => ?_, fun x hx => by rw [hr]; exact h.spLe x hx, habove,
    by rw [hm]; exact h.fields.write hwf⟩
  have hxx : x = x0 := by rw [hx0] at hx; exact (Option.some.inj hx).symm
  subst hxx
  have hsp0 := hsp x hx
  have hlt := (s0.reg Reg.sp).isLt
  unfold Fn.slotsAfter at hp
  cases hoff : f.offOf e with
  | none => rw [hoff] at hp; simp at hp
  | some c =>
    rw [hoff] at hp
    obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
    have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
    subst hx'x
    simp only at hp
    -- the old slots that the store misses
    have hkeep : ∀ q ∈ S.slots, (q.1 + 4 ≤ c ∨ c + w ≤ q.1) →
        -(f.sig.stack : Int) ≤ q.1 ∧ q.1 + 4 ≤ 0 ∧
          HasInt ι (read32 s'.mem (BitVec.ofInt 32 (ι x' + q.1))) q.2 := by
      intro q hq hap
      obtain ⟨r1, r2, r3⟩ := h.slots q hq x' hx
      refine ⟨r1, r2, ?_⟩
      rw [hm, read32_writeLE_of_apart]
      · exact r3
      · intro i hi j hj he
        have e1 := congrArg BitVec.toNat he
        have e2 := (slot_mem hsp0 hstk r1 r2 hi).2
        have e3 := toNat_add_ofNat a j (by omega)
        omega
    cases hv : S.reg rs2 with
    | none =>
      rw [hv] at hp
      simp only at hp
      obtain ⟨hq, hap⟩ := List.mem_filter.1 hp
      exact hkeep p hq (by simpa using hap)
    | some v =>
      rw [hv] at hp
      simp only at hp
      by_cases hw4 : w = 4
      · subst hw4
        simp only [↓reduceIte] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · -- the new slot
          have hca : a = BitVec.ofInt 32 (ι x' + c) := by
            apply BitVec.eq_of_toNat_eq
            rw [ofInt_toNat (by omega) (by omega)]
            omega
          refine ⟨by omega, by omega, ?_⟩
          rw [← hca, hm, read32_writeLE_self]
          exact h.reg hv
        · obtain ⟨hq, hap⟩ := List.mem_filter.1 hp
          exact hkeep p hq (by simpa using hap)
      · simp only [hw4, ↓reduceIte] at hp
        obtain ⟨hq, hap⟩ := List.mem_filter.1 hp
        exact hkeep p hq (by simpa using hap)

/-- A load the checker accepts through `stackOk`: allowed by the permission at the current sp,
    aligned, and, when the address is a slot, the word read is the slot's type. -/
theorem load_stack_sound {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι : Val} {P : Perm}
    (hP : P.stk = Spec.stackRegion s0 f.sig.stack) (h : Holds f ι0 S s ι)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    {op : LdOp} {rd rs1 : Reg} {off : BitVec 12} {a : IExpr} (ha : S.reg rs1 = some a)
    (hc : f.stackOk S (a.add (.lit off.toInt)) op.width = true) :
    InstrOk P (.load op rd rs1 off) s ∧ aligned (ea s rs1 off) op.width ∧
      ∀ v, f.slotTy S (a.add (.lit off.toInt)) = some v →
        HasInt ι (read32 s.mem (ea s rs1 off)) v := by
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  have hw0 : 0 < op.width := by cases op <;> simp [LdOp.width]
  obtain ⟨x, hx, hae, hlo, hhi, hbytes, hal'⟩ := stack_access h hsp hal hstk hea hw0 hc
  refine ⟨Or.inl fun i hi => Or.inr ?_, ?_, ?_⟩
  · show P.stk.mem _ ∧ _
    rw [hP]; exact hbytes i hi
  · rcases hal' with h1 | h1
    · unfold aligned; rw [h1]; exact Nat.mod_one _
    · exact h1
  · intro v hv
    unfold Fn.slotTy at hv
    cases hoff : f.offOf (a.add (.lit off.toInt)) with
    | none => rw [hoff] at hv; cases hv
    | some c =>
      rw [hoff] at hv
      simp only [Option.bind_some] at hv
      obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
      have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
      subst hx'x
      obtain ⟨r1, r2, r3⟩ := h.slots _ (Typed.lookup_mem hv) x' hx
      have hca : ea s rs1 off = BitVec.ofInt 32 (ι x' + c) := by
        have hlt := (s0.reg Reg.sp).isLt
        have := hsp x' hx
        apply BitVec.eq_of_toNat_eq
        rw [ofInt_toNat (by omega) (by omega)]
        omega
      rw [hca]
      exact r3

/-- A store the checker accepts through `stackOk`: allowed by the permission at the current sp,
    aligned, and the slots after it hold. -/
theorem store_stack_sound {f : Fn} {ι0 : Val} {S : Ty} {s s' s0 : State} {ι : Val} {P : Perm}
    (hP : P.stk = Spec.stackRegion s0 f.sig.stack) (h : Holds f ι0 S s ι)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {a : IExpr} (ha : S.reg rs1 = some a)
    (hc : f.stackOk S (a.add (.lit off.toInt)) op.width = true)
    (hr : ∀ r, s'.reg r = s.reg r)
    (hm : s'.mem = writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)
    (hfs : ∀ y, f.FieldByte ι0 y → ¬ (Spec.stackRegion s0 f.sig.stack).mem y) :
    InstrOk P (.store op rs1 rs2 off) s ∧ aligned (ea s rs1 off) op.width ∧
      Holds f ι0 { S with slots := f.slotsAfter S (a.add (.lit off.toInt)) op.width (S.reg rs2) }
        s' ι := by
  have hea : HasInt ι (ea s rs1 off) (a.add (.lit off.toInt)) :=
    hasInt_add (h.reg ha) (hasInt_signExtend ι off)
  have hw0 : 0 < op.width := by cases op <;> simp [StOp.width]
  obtain ⟨x, hx, hae, hlo, hhi, hbytes, hal'⟩ := stack_access h hsp hal hstk hea hw0 hc
  refine ⟨Or.inl fun i hi => Or.inr ?_, ?_, ?_⟩
  · show P.stk.mem _ ∧ _
    rw [hP]; exact hbytes i hi
  · rcases hal' with h1 | h1
    · unfold aligned; rw [h1]; exact Nat.mod_one _
    · exact h1
  · exact h.store_stack hsp hstk hr hm hw0 x hx hae hlo hhi (by
      have := (hbytes 0 hw0).2
      simpa using this) (fun j hj hy => hfs _ hy (hbytes j hj).1)

/-! ### The top of the stack region -/

/-- The current sp of a described state is within the stack region's bounds: not above the entry sp and
    not below `sp₀ - stack`. -/
theorem Holds.sp_in_bounds {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) :
    (s.reg Reg.sp).toNat ≤ (s0.reg Reg.sp).toNat ∧
      (s0.reg Reg.sp).toNat - f.sig.stack ≤ (s.reg Reg.sp).toNat := by
  obtain ⟨x, hx⟩ := hspv
  have := h.spLe x hx
  have := hsp x hx
  omega

theorem lookup_some_of_mem {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α)
    (h : a ∈ l.map (·.1)) : ∃ b, l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons] at h
    by_cases hp : p.1 = a
    · exact ⟨p.2, by simp [List.lookup, hp]⟩
    · have := ih (h.resolve_left (fun e => hp e.symm))
      obtain ⟨b, hb⟩ := this
      have hne : (a == p.1) = false := beq_eq_false_iff_ne.2 (fun e => hp e.symm)
      exact ⟨b, by simp [List.lookup, hne, hb]⟩

/-- The entry sp has a variable. -/
theorem spVar_some {f : Fn} (h : f.regVar.map (·.1) = keptRegs) : ∃ x, f.spVar = some x := by
  unfold Fn.spVar
  exact lookup_some_of_mem f.regVar Reg.sp (by rw [h]; decide)

end NoCompiler.RV32
