import NoCompiler.RV32.Sound.Load
import NoCompiler.RV32.Sound.Store
import NoCompiler.RV32.Sound.Stack

/-
Lemma 2 for RV32, instruction by instruction: from a state the point's type describes, the
instruction the rule table names is allowed by the permission, does not fault, and lands at one of
the rule's successors with the successor's type describing the new state. A store changes the
memory, which `Holds` does not speak of, so its successor's type is its own.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-! ### The rule table, inverted -/

theorem effect_jal (rd : Reg) (off : BitVec 21) :
    (Instr.jal rd off).effect =
      if rd = 0 then .jump (off.signExtend 32) else if rd = Reg.ra then .call else .reject := rfl

theorem effect_jalr (rd rs1 : Reg) (off : BitVec 12) :
    (Instr.jalr rd rs1 off).effect =
      if rd = 0 ∧ rs1 = Reg.ra ∧ off = 0 then .ret else if rd = Reg.ra then .call else .reject := rfl

theorem effect_branch {i : Instr} {op : BrOp} {rs1 rs2 : Reg} {off : Word}
    (h : i.effect = .branch op rs1 rs2 off) : ∃ off', i = .branch op rs1 rs2 off' ∧ off = off'.signExtend 32 := by
  cases i with
  | branch op' rs1' rs2' off' =>
    simp only [Instr.effect, Effect.branch.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  | jal rd off' => rw [effect_jal] at h; split at h <;> (try split at h) <;> cases h
  | jalr rd rs1' off' => rw [effect_jalr] at h; split at h <;> (try split at h) <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_jump {i : Instr} {off : Word}
    (h : i.effect = .jump off) : ∃ off', i = .jal 0 off' ∧ off = off'.signExtend 32 := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' =>
    rw [effect_jal] at h
    split at h
    · rename_i hr; subst hr; cases h; exact ⟨_, rfl, rfl⟩
    · split at h <;> cases h
  | jalr rd rs1' off' => rw [effect_jalr] at h; split at h <;> (try split at h) <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_load {i : Instr} {op : LdOp} {rd rs1 : Reg} {off : BitVec 12}
    (h : i.effect = .load op rd rs1 off) : i = .load op rd rs1 off := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' => rw [effect_jal] at h; split at h <;> (try split at h) <;> cases h
  | jalr rd rs1' off' => rw [effect_jalr] at h; split at h <;> (try split at h) <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd' rs1' imm =>
    simp only [Instr.effect, Effect.load.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_store {i : Instr} {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12}
    (h : i.effect = .store op rs1 rs2 off) : i = .store op rs1 rs2 off := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' => rw [effect_jal] at h; split at h <;> (try split at h) <;> cases h
  | jalr rd rs1' off' => rw [effect_jalr] at h; split at h <;> (try split at h) <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm =>
    simp only [Instr.effect, Effect.store.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_ret {i : Instr} (h : i.effect = .ret) : i = .jalr 0 1 0 := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' => rw [effect_jal] at h; split at h <;> (try split at h) <;> cases h
  | jalr rd rs1' off' =>
    rw [effect_jalr] at h
    split at h
    · rename_i hr; obtain ⟨rfl, rfl, rfl⟩ := hr; rfl
    · split at h <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_call {i : Instr} (h : i.effect = .call) :
    (∃ off, i = .jal Reg.ra off) ∨ ∃ rs1 off, i = .jalr Reg.ra rs1 off := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' =>
    rw [effect_jal] at h
    split at h
    · cases h
    · rename_i hr
      split at h
      · rename_i hra; subst hra; exact .inl ⟨_, rfl⟩
      · cases h
  | jalr rd rs1' off' =>
    rw [effect_jalr] at h
    split at h
    · cases h
    · split at h
      · rename_i hra; subst hra; exact .inr ⟨_, _, rfl⟩
      · cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd imm => simp [Instr.effect] at h
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h

theorem effect_auipc {i : Instr} {rd : Reg} {imm : BitVec 20} (h : i.effect = .auipc rd imm) :
    i = .auipc rd imm := by
  cases i with
  | branch op' rs1' rs2' off' => simp [Instr.effect] at h
  | jal rd off' => rw [effect_jal] at h; split at h <;> (try split at h) <;> cases h
  | jalr rd rs1' off' => rw [effect_jalr] at h; split at h <;> (try split at h) <;> cases h
  | lui rd imm => simp [Instr.effect] at h
  | auipc rd' imm' =>
    simp only [Instr.effect, Effect.auipc.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | load op' rd rs1' imm => simp [Instr.effect] at h
  | store op' rs1' rs2' imm => simp [Instr.effect] at h
  | iop op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | shift op' rd rs1' imm => cases op' <;> simp [Instr.effect] at h
  | rop op' rd rs1' rs2' => cases op' <;> simp [Instr.effect] at h


/-! ### Writes -/

theorem write_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {i : Instr} {rd : Reg} {form : Form} (he : i.effect = .write rd form)
    (len : Nat) :
    InstrOk P i s ∧ ∃ v, exec i len s = some ((s.setReg rd v).setPc (s.pc + BitVec.ofNat 32 len)) ∧
      ∀ e, form.ty S = some e → HasInt ι v e := by
  cases i with
  | iop op rd' rs1 imm =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;>
      first
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by
           simp only [Form.ty, Option.map_eq_some_iff] at hty
           obtain ⟨a, ha, rfl⟩ := hty
           exact hasInt_add (h.reg ha) (hasInt_signExtend ι imm)⟩)
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by simp [Form.ty] at hty⟩)
      | (cases he)
  | shift op rd' rs1 sh =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;>
      first
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by
           simp only [Form.ty, Option.map_eq_some_iff] at hty
           obtain ⟨a, ha, rfl⟩ := hty
           exact hasInt_shl (h.reg ha) _⟩)
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by simp [Form.ty] at hty⟩)
      | (cases he)
  | rop op rd' rs1 rs2 =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;>
      first
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by
           simp only [Form.ty] at hty
           split at hty
           · rename_i a b ha hb
             cases hty
             exact hasInt_add (h.reg ha) (h.reg hb)
           · cases hty⟩)
      | (obtain ⟨rfl, rfl⟩ := he
         exact ⟨trivial, _, rfl, fun e hty => by simp [Form.ty] at hty⟩)
      | (cases he)
  | lui rd imm => simp [Instr.effect] at he
  | auipc rd imm => simp [Instr.effect] at he
  | jal rd off => rw [effect_jal] at he; split at he <;> (try split at he) <;> cases he
  | jalr rd rs1 off => rw [effect_jalr] at he; split at he <;> (try split at he) <;> cases he
  | branch op rs1 rs2 off => simp [Instr.effect] at he
  | load op rd rs1 imm => simp [Instr.effect] at he
  | store op rs1 rs2 imm => simp [Instr.effect] at he


/-! ### Landing at a successor -/

/-- The state after the instruction is at one of the successors, described by its type. -/
def Lands (f : Fn) (ι0 : Val) (ι : Val) (s' : State) (outs : List (Nat × Ty)) : Prop :=
  ∃ p ∈ outs, s'.pc = f.pcOf p.1 ∧ ∃ ι', Holds f ι0 p.2 s' ι' ∧ ∀ x < f.fresh, ι' x = ι x

theorem writeTy_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) (rd : Reg) (hne : rd ≠ Reg.sp) {form : Form}
    {v : Word} (hv : ∀ e, form.ty S = some e → HasInt ι v e) :
    ∃ ι', Holds f ι0 (f.writeTy S rd form) (s.setReg rd v) ι' ∧ ∀ x < f.fresh, ι' x = ι x := by
  unfold Fn.writeTy
  split
  · rename_i e he
    exact ⟨ι, h.setReg rd hne (hv e he), fun _ _ => rfl⟩
  · have h' := h.fresh (x := f.freshAt S) (by unfold Fn.freshAt; omega) (by unfold Fn.freshAt; omega)
      hpf hgv v.toNat
    refine ⟨_, h'.setAny rd hne (by simp [setVal]), fun x hx => ?_⟩
    have : x ≠ f.freshAt S := by unfold Fn.freshAt; omega
    simp [setVal, this]

/-- `x = y` exactly when their types are congruent modulo 2^32. -/
theorem eqMod32_holds {ι : Val} {x y : Word} {a b : IExpr} (hx : HasInt ι x a) (hy : HasInt ι y b) :
    (eqMod32 a b).holds ι ↔ x = y := by
  unfold HasInt at hx hy
  have := x.isLt; have := y.isLt
  simp only [Constr.holds, eqMod32, Constr.eval, decide_eq_true_eq, IExpr.eval_sub, c32]
  constructor
  · intro hd
    apply BitVec.eq_of_toNat_eq
    omega
  · intro hxy
    subst hxy
    omega

theorem brFacts_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    (op : BrOp) (rs1 rs2 : Reg) :
    (evalBr op (s.reg rs1) (s.reg rs2) = true → ∀ p ∈ (brFacts S op rs1 rs2).1, p.holds ι) ∧
    (evalBr op (s.reg rs1) (s.reg rs2) = false → ∀ p ∈ (brFacts S op rs1 rs2).2, p.holds ι) := by
  unfold brFacts
  split
  · rename_i a b ha hb
    have hi := eqMod32_holds (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩
    · simp only [evalBr, beq_iff_eq] at hc
      simp only [List.mem_singleton] at hp; subst hp
      exact hi.2 hc
    · simp only [evalBr, beq_eq_false_iff_ne, ne_eq] at hc
      simp only [List.mem_singleton] at hp; subst hp
      simp only [Constr.holds, Constr.eval, Bool.not_eq_true']
      exact (Bool.eq_false_iff.2 fun hh => hc (hi.1 hh))
  · rename_i a b ha hb
    have hi := eqMod32_holds (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩
    · simp only [evalBr, bne_iff_ne, ne_eq] at hc
      simp only [List.mem_singleton] at hp; subst hp
      simp only [Constr.holds, Constr.eval, Bool.not_eq_true']
      exact (Bool.eq_false_iff.2 fun hh => hc (hi.1 hh))
    · simp only [evalBr, bne_eq_false_iff_eq] at hc
      simp only [List.mem_singleton] at hp; subst hp
      exact hi.2 hc
  · simp

/-- `s` with the pc changed is still described by the same type. -/
theorem Holds.setPc {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    (p : Word) : Holds f ι0 S (s.setPc p) ι := h.of_regs (fun _ => rfl) rfl

/-- A type with the same registers and facts and some of the slots. -/
theorem Holds.slots_sub {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hr : S'.regs = S.regs) (hf : S'.facts = S.facts)
    (hs : ∀ p ∈ S'.slots, p ∈ S.slots) : Holds f ι0 S' s ι :=
  ⟨fun p hp => h.regs p (hr ▸ hp), fun p hp => h.facts p (hf ▸ hp), h.glob, h.prot,
    fun p hp x hx => h.slots p (hs p hp) x hx, h.spLe, fun p hp x hx => h.slotsAbove p (hs p hp) x hx⟩

/-- The type after a load from the stack describes the state after it. -/
theorem loadTy_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) (op : LdOp) (rd : Reg) (hne : rd ≠ Reg.sp) {e : IExpr} {a : Word}
    (hslot : ∀ v, f.slotTy S e = some v → HasInt ι (read32 s.mem a) v) :
    ∃ ι', Holds f ι0 (f.loadTy S op rd e) (s.setReg rd (loadVal op s.mem a)) ι' ∧
      ∀ x < f.fresh, ι' x = ι x := by
  unfold Fn.loadTy
  cases op <;> first
    | exact writeTy_holds hpf hgv h rd hne (form := .any) (fun e he => by simp [Form.ty] at he)
    | (cases hsl : f.slotTy S e with
       | none => exact writeTy_holds hpf hgv h rd hne (form := .any) (fun e he => by simp [Form.ty] at he)
       | some v => exact ⟨ι, h.setReg rd hne (hslot v hsl), fun _ _ => rfl⟩)

/-- A step that leaves sp where it was loses no byte (`Perm.Havoc.eq_of_sp`): whatever the havoc
    makes of the result, it lands where the plain result does. -/
theorem lands_havoc_of_sp {f : Fn} {ι0 : Val} {ι : Val} {P : Perm} {s s1 : State}
    {outs : List (Nat × Ty)} (hsp : s1.reg Reg.sp = s.reg Reg.sp) (h : Lands f ι0 ι s1 outs) :
    ∀ s', P.Havoc s s1 s' → Lands f ι0 ι s' outs := by
  intro s' hh
  rw [hh.eq_of_sp hsp]
  exact h

/-- A step that leaves sp where it was leaves it not above the top of the stack region. -/
theorem spOk_same {f : Fn} {ι0 : Val} {S : Ty} {s s1 s0 : State} {ι : Val} {P : Perm}
    (hP : P.stk = Spec.stackRegion s0 f.sig.stack) (hn : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (h : Holds f ι0 S s ι)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat) (hspv : ∃ x, f.spVar = some x)
    (h1 : s1.reg Reg.sp = s.reg Reg.sp) : P.spOk (s1.reg Reg.sp) := by
  obtain ⟨b1, b2⟩ := h.sp_in_bounds hsp hspv
  rw [h1]
  exact Spec.spOk_of_bounds hP hn b1 b2

/-! ### Each rule -/

theorem succs_sound {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι ιp : Val} {P : Perm} {k : Nat}
    (hsig : f.sigOk = true) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr))
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hwclear : ∀ r ∈ P.wr, ∀ x, r.mem x → ¬ (Spec.stackRegion s0 f.sig.stack).mem x)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) (hev : f.entry.toNat % 2 = 0)
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) {d : Decoded} (hlen : d.len = 2 ∨ d.len = 4)
    (hnc : d.instr.effect ≠ Effect.call)
    {outs : List (Nat × Ty)} (hs : f.succs k S d = some outs) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧ P.spOk (s1.reg Reg.sp) ∧
      ∀ s', P.Havoc s s1 s' → Lands f ι0 ι s' outs := by
  unfold Fn.succs at hs
  cases he : d.instr.effect with
  | write rd form =>
    rw [he] at hs
    obtain ⟨hok, v, hex, hty⟩ := write_sound (P := P) h he d.len
    by_cases hrd : rd = Reg.sp
    · subst hrd
      simp only [↓reduceIte] at hs
      cases hf : form.ty S with
      | none => simp [hf] at hs
      | some e =>
        simp only [hf] at hs
        cases hoff : f.offOf e with
        | none => simp [hoff] at hs
        | some c =>
          simp only [hoff] at hs
          by_cases hc : (-(f.sig.stack : Int) ≤ c ∧ c ≤ 0)
          · simp only [hc, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            have h1 := h.slots_sub (S' := { S with
              slots := S.slots.filter fun p => decide (c ≤ p.1) }) rfl rfl (fun p hp =>
                (List.mem_filter.1 hp).1)
            -- the new sp is `sp₀ + c`, not above `sp₀`, and not above any kept slot
            have hnew : ∀ x, f.spVar = some x →
                ((((s.setReg Reg.sp v).reg Reg.sp).toNat : Int) ≤ ι x ∧
                  ι x - f.sig.stack ≤ (((s.setReg Reg.sp v).reg Reg.sp).toNat : Int)) ∧
                ∀ q ∈ S.slots.filter (fun p => decide (c ≤ p.1)),
                  (((s.setReg Reg.sp v).reg Reg.sp).toNat : Int) ≤ ι x + q.1 := by
              intro x hx
              obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
              have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
              subst hx'x
              have hv := hty e hf
              unfold HasInt at hv
              rw [State.reg_setReg_self s (by decide) v]
              have hx0 := hsp x' hx
              have hlt := (s0.reg Reg.sp).isLt
              have hvl := v.isLt
              obtain ⟨hc1, hc2⟩ := hc
              refine ⟨⟨by omega, by omega⟩, fun q hq => ?_⟩
              have : c ≤ q.1 := by simpa using (List.mem_filter.1 hq).2
              omega
            have h2 := h1.setReg_gen Reg.sp (hty e hf) hnew
            have hspok : P.spOk (((s.setReg Reg.sp v).setPc (s.pc + BitVec.ofNat 32 d.len)).reg
                Reg.sp) := by
              obtain ⟨x, hx⟩ := hspv
              have h1 := (hnew x hx).1.1
              have h1' := (hnew x hx).1.2
              have h2 := hsp x hx
              rw [State.reg_setPc]
              exact Spec.spOk_of_bounds hstkP hstkle (by omega) (by omega)
            refine ⟨hok, _, hex, hspok, fun s' hh => ⟨_, List.mem_singleton_self _, ?_, ι, ?_, fun _ _ => rfl⟩⟩
            · rw [hh.pc]
              simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
            · -- the bytes that cross the new sp are not those of a kept slot
              refine (h2.setPc _).havoc hh (fun q hq x hx i hi => ?_)
              obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
              have hq2' : c ≤ q.1 := by simpa using hq2
              obtain ⟨r1, r2, -⟩ := h.slots q hq1 x hx
              obtain ⟨hmem, hbyte⟩ := slot_mem (hsp x hx) hstkle r1 r2 hi
              refine ⟨fun hl => ?lost, fun hg => ?gained⟩
              case gained =>
                -- lowering: a kept slot was at or above the old sp, so it is not gained
                exact hg.1 ⟨by rw [hstkP]; exact hmem, by have := h.slotsAbove q hq1 x hx; omega⟩
              obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
              have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
              subst hx'x
              have hv := hty e hf
              unfold HasInt at hv
              have hsp1 : ((s.setReg Reg.sp v).setPc (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = v :=
                State.reg_setReg_self s (by decide) v
              have hl2 := hl.2
              unfold Perm.stackAt at hl2
              rw [hsp1] at hl2
              have hx0 := hsp x' hx
              have hlt := (s0.reg Reg.sp).isLt
              have hvl := v.isLt
              obtain ⟨hc1, hc2⟩ := hc
              exact hl2 ⟨hl.1.1, by omega⟩
          · simp [hc] at hs
    · simp only [hrd, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      obtain ⟨ι', h', hlow⟩ := writeTy_holds hpf hgv h rd hrd hty
      have hs1 : ((s.setReg rd v).setPc (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
        rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
      refine ⟨hok, _, hex, spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hs1
        ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
      simp only [State.setPc, hpc]
      exact Fn.pcOf_len k hlen
  | branch op rs1 rs2 off =>
    rw [he] at hs
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨off', hi, rfl⟩ := effect_branch he
    obtain ⟨htj, hjlt⟩ := Fn.target_sound hj
    have hfb := brFacts_sound h op rs1 rs2
    rw [hi]
    refine ⟨trivial, ?_⟩
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · have hal : aligned (s.pc + off'.signExtend 32) 2 := by
        rw [hpc, htj]; exact Fn.pcOf_aligned hev j
      refine ⟨s.setPc (s.pc + off'.signExtend 32), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp rfl
        ⟨_, List.mem_cons_self .., ?_, _, ((h.addFacts (hfb.1 hb)).setPc _), fun _ _ => rfl⟩⟩
      · simp [exec, hb, jumpTo, hal]
      · simp only [State.setPc, hpc, htj]
    · have hb' : evalBr op (s.reg rs1) (s.reg rs2) = false := by simpa using hb
      refine ⟨s.setPc (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp rfl
        ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_, _,
        ((h.addFacts (hfb.2 hb')).setPc _), fun _ _ => rfl⟩⟩
      · simp [exec, hb']
      · simp only [State.setPc, hpc]; exact Fn.pcOf_len k hlen
  | jump off =>
    rw [he] at hs
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨off', hi, rfl⟩ := effect_jump he
    obtain ⟨htj, hjlt⟩ := Fn.target_sound hj
    have hal : aligned (s.pc + off'.signExtend 32) 2 := by
      rw [hpc, htj]; exact Fn.pcOf_aligned hev j
    rw [hi]
    refine ⟨trivial, s.setPc (s.pc + off'.signExtend 32), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp rfl
      ⟨_, List.mem_singleton_self _, ?_, _, h.setPc _, fun _ _ => rfl⟩⟩
    · simp [exec, State.setReg, jumpTo, hal]
    · simp only [State.setPc, hpc, htj]
  | load op rd rs1 off =>
    rw [he] at hs
    dsimp only at hs
    have hi := effect_load he
    cases hra : S.reg rs1 with
    | none => rw [hra] at hs; cases hs
    | some a =>
      rw [hra] at hs
      by_cases hrd : rd = Reg.sp
      · simp [hrd] at hs
      · by_cases hl : f.loadOk S (a.add (.lit off.toInt)) op.width = true
        · simp only [hrd, hl, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          obtain ⟨hok, hal⟩ := load_sound hsig h hι (fun b hb x hk => (hP b hb x hk).1) hra hl
          obtain ⟨ι', h', hlow⟩ := writeTy_holds hpf hgv h rd hrd (form := .any)
            (v := loadVal op s.mem (ea s rs1 off)) (fun e he => by simp [Form.ty] at he)
          rw [hi]
          have hs1 : ((s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
              (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
            rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
          refine ⟨hok, (s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc (s.pc + BitVec.ofNat 32 d.len),
            ?_, spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hs1
              ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
          · simp [exec, hal]
          · simp only [State.setPc, hpc]
            exact Fn.pcOf_len k hlen
        · by_cases hst : f.stackOk S (a.add (.lit off.toInt)) op.width = true
          · simp only [hrd, hl, hst, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            obtain ⟨hok, hal', hslot⟩ := load_stack_sound hstkP h hsp hal hstkle hra hst
            obtain ⟨ι', h', hlow⟩ := loadTy_holds hpf hgv h op rd hrd hslot
            rw [hi]
            have hs1 : ((s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
                (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
              rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
            refine ⟨hok, (s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc (s.pc + BitVec.ofNat 32 d.len),
              ?_, spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hs1
                ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
            · simp [exec, hal']
            · simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
          · simp only [hrd, hl, hst, Bool.false_eq_true, ↓reduceIte] at hs
            cases hs
  | store op rs1 rs2 off =>
    rw [he] at hs
    dsimp only at hs
    have hi := effect_store he
    cases hra : S.reg rs1 with
    | none => rw [hra] at hs; cases hs
    | some a =>
      rw [hra] at hs
      by_cases hl : f.storeOk S (a.add (.lit off.toInt)) op.width = true
      · simp only [hl, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        obtain ⟨hwr, hal'⟩ := store_sound (rs2 := rs2) hsig h hι (fun b hb x hk hm => (hP b hb x hk).2 hm) hra hl
        have hok : InstrOk P (.store op rs1 rs2 off) s := fun i hi => Or.inl (hwr i hi)
        have hout : ∀ j, j < op.width → ¬ (Spec.stackRegion s0 f.sig.stack).mem (ea s rs1 off + BitVec.ofNat 32 j) := by
          intro j hj hm
          obtain ⟨r, hr, hrm⟩ := hwr j hj
          exact hwclear r hr _ hrm hm
        have hH := h.store_out (s' := (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
            (s.pc + BitVec.ofNat 32 d.len)) hsp hstkle (fun _ => rfl) (a := ea s rs1 off)
            (v := (s.reg rs2).toNat) (w := op.width) rfl hout
        rw [hi]
        refine ⟨hok, (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
          (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp rfl
          ⟨_, List.mem_singleton_self _, ?_, ι, hH, fun _ _ => rfl⟩⟩
        · simp [exec, hal']
        · simp only [State.setPc, hpc]
          exact Fn.pcOf_len k hlen
      · by_cases hst : f.stackOk S (a.add (.lit off.toInt)) op.width = true
        · simp only [hl, hst, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          obtain ⟨hok, hal', hH⟩ := store_stack_sound (s' := (s.setMem (writeLE s.mem (ea s rs1 off)
            (s.reg rs2).toNat op.width)).setPc (s.pc + BitVec.ofNat 32 d.len)) hstkP h hsp hal hstkle
            hra hst (fun _ => rfl) rfl
          rw [hi]
          refine ⟨hok, (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
            (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp rfl
            ⟨_, List.mem_singleton_self _, ?_, ι, hH, fun _ _ => rfl⟩⟩
          · simp [exec, hal']
          · simp only [State.setPc, hpc]
            exact Fn.pcOf_len k hlen
        · simp only [hl, hst, Bool.false_eq_true, ↓reduceIte] at hs
          cases hs
  | call => exact absurd he hnc
  | auipc rd imm =>
    rw [he] at hs
    have hi := effect_auipc he
    by_cases hrd : rd = Reg.sp
    · simp [hrd] at hs
    · simp only [hrd, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      rw [hi]
      have hv : HasInt ι (s.pc + imm.setWidth 32 <<< 12)
          (.lit ((f.pcOf k + imm.setWidth 32 <<< 12).toNat : Int)) := by
        rw [hpc]; simp [HasInt, IExpr.eval_lit]
      have hs1 : ((s.setReg rd (s.pc + imm.setWidth 32 <<< 12)).setPc
          (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
        rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
      refine ⟨trivial, (s.setReg rd (s.pc + imm.setWidth 32 <<< 12)).setPc (s.pc + BitVec.ofNat 32 d.len),
        by simp [exec], spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hs1
          ⟨_, List.mem_singleton_self _, ?_, ι, (h.setReg rd hrd hv).setPc _, fun _ _ => rfl⟩⟩
      simp only [State.setPc, hpc]
      exact Fn.pcOf_len k hlen
  | ret => rw [he] at hs; cases hs
  | reject => rw [he] at hs; cases hs

end NoCompiler.RV32
