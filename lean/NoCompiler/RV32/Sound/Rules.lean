import NoCompiler.RV32.Sound.Load
import NoCompiler.RV32.Sound.Store
import NoCompiler.RV32.Sound.Field
import NoCompiler.RV32.Sound.Arith
import NoCompiler.RV32.Sound.Ret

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

theorem effect_csr (op : CsrOp) (rd : Reg) (src : CsrSrc) (c : BitVec 12) :
    (Instr.csr op rd src c).effect = if csrOk op rd src c then .write rd .any else .reject := rfl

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h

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
  | csr op' rd src c => rw [effect_csr] at h; split at h <;> cases h


/-! ### Writes -/

/-- A register write after a change of the CSRs is the register write with those CSRs. -/
theorem State.setReg_setPc_csr (s : State) (cs : BitVec 12 → Word) (rd : Reg) (v p : Word) :
    (({ s with csr := cs } : State).setReg rd v).setPc p = { (s.setReg rd v).setPc p with csr := cs } := by
  unfold State.setReg State.setPc
  split <;> rfl

/-- The instruction writes `rd` and goes to the next one; (unit U19c) a CSR instruction also writes
    its CSR, so the state after it is the register write with other CSRs (`cs`). -/
theorem write_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {P : Perm}
    (h : Holds f ι0 S s ι) {i : Instr} {rd : Reg} {form : Form} (he : i.effect = .write rd form)
    (len : Nat) :
    InstrOk P i s ∧ ∃ v cs, exec i len s =
      some { (s.setReg rd v).setPc (s.pc + BitVec.ofNat 32 len) with csr := cs } ∧
      form.Writes s v := by
  cases i with
  | lui rd' imm =>
    simp only [Instr.effect, Effect.write.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨trivial, _, _, rfl, rfl⟩
  | iop op rd' rs1 imm =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
      first
      | exact ⟨trivial, _, _, rfl, rfl⟩
      | exact ⟨trivial, _, _, rfl, trivial⟩
  | shift op rd' rs1 sh =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
      first
      | exact ⟨trivial, _, _, rfl, rfl⟩
      | exact ⟨trivial, _, _, rfl, trivial⟩
  | rop op rd' rs1 rs2 =>
    cases op <;> simp only [Instr.effect, Effect.write.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
      first
      | exact ⟨trivial, _, _, rfl, rfl⟩
      | exact ⟨trivial, _, _, rfl, trivial⟩
  | auipc rd imm => simp [Instr.effect] at he
  | jal rd off => rw [effect_jal] at he; split at he <;> (try split at he) <;> cases he
  | jalr rd rs1 off => rw [effect_jalr] at he; split at he <;> (try split at he) <;> cases he
  | branch op rs1 rs2 off => simp [Instr.effect] at he
  | load op rd rs1 imm => simp [Instr.effect] at he
  | store op rs1 rs2 imm => simp [Instr.effect] at he
  | csr op rd' src c =>
    rw [effect_csr] at he
    split at he
    · rename_i hc
      simp only [Effect.write.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [csrOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      obtain ⟨hr, hw⟩ := hc
      refine ⟨⟨fun h => hr.resolve_left (by simp [h]), fun h => hw.resolve_left (by simp [h])⟩,
        s.csr c, ?_⟩
      cases hwr : op.writes src
      · simp only [exec, hwr]
        exact ⟨_, rfl, trivial⟩
      · simp only [exec, hwr, ↓reduceIte]
        exact ⟨_, congrArg some (State.setReg_setPc_csr s _ rd' _ _), trivial⟩
    · cases he


/-! ### Landing at a successor -/

/-- The state after the instruction is at one of the successors, described by its type. -/
def Lands (f : Fn) (ι0 : Val) (ι : Val) (s' : State) (outs : List (Nat × Ty)) : Prop :=
  ∃ p ∈ outs, s'.pc = f.pcOf p.1 ∧ ∃ ι', Holds f ι0 p.2 s' ι' ∧ ∀ x < f.fresh, ι' x = ι x

theorem writeTy_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) (rd : Reg) (hne : rd ≠ Reg.sp) {form : Form}
    {v : Word} (hv : form.Writes s v) :
    ∃ ι', Holds f ι0 (f.writeTy S rd form) (s.setReg rd v) ι' ∧ ∀ x < f.fresh, ι' x = ι x := by
  have hx1 : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega
  have hx2 : f.fresh ≤ f.freshAt S := by unfold Fn.freshAt; omega
  obtain ⟨t, hv', hf⟩ := Form.sound (regsFresh_of_holds h hx1) h.facts hv
  have h' := h.fresh hx1 hx2 hpf hgv t
  unfold Fn.writeTy
  refine ⟨setVal ι (f.freshAt S) t, (h'.setReg rd hne hv').addFacts hf, fun y hy => ?_⟩
  have : y ≠ f.freshAt S := by unfold Fn.freshAt; omega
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

/-! ### Comparisons (unit U13) -/

/-- Under its condition, `cmpRead lo e` reads as a value in the window from `lo` that is `e`
    modulo 2^32. -/
theorem cmpRead_spec {ι : Val} (lo : Int) (e : IExpr)
    (hg : ∀ g, (cmpRead lo e).2 = some g → g.holds ι) :
    lo ≤ (cmpRead lo e).1.eval ι ∧ (cmpRead lo e).1.eval ι < lo + 2 ^ 32 ∧
      ((cmpRead lo e).1.eval ι - e.eval ι) % 2 ^ 32 = 0 := by
  unfold cmpRead at hg ⊢
  rcases hl : litOf (some e) with _ | c
  · simp only [hl] at hg ⊢
    have := hg _ rfl
    simp only [inWindow, Constr.holds, Constr.lt, Constr.eval, Bool.and_eq_true, decide_eq_true_eq,
      IExpr.eval_lit, IExpr.eval_add] at this
    refine ⟨this.1, by omega, by simp⟩
  · simp only
    unfold litOf at hl
    obtain ⟨e', he', h2⟩ := Option.bind_eq_some_iff.1 hl
    cases he'
    split at h2
    · rename_i hne
      cases h2
      have hev : e.eval ι = e.const := by
        simp only [List.isEmpty_iff] at hne
        simp [IExpr.eval, hne]
      simp only [IExpr.eval_lit, hev]
      omega
    · cases h2

/-- The unsigned reading of a register of type `e` (`toNat`) is what `cmpRead 0 e` reads it as. -/
theorem cmpRead_toNat {ι : Val} {w : Word} {e : IExpr} (h : HasInt ι w e)
    (hg : ∀ g, (cmpRead 0 e).2 = some g → g.holds ι) : (w.toNat : Int) = (cmpRead 0 e).1.eval ι := by
  have := cmpRead_spec 0 e hg
  have := w.isLt
  unfold HasInt at h
  omega

/-- The signed reading of a register of type `e` (`toInt`) is what `cmpRead (-2^31) e` reads it as. -/
theorem cmpRead_toInt {ι : Val} {w : Word} {e : IExpr} (h : HasInt ι w e)
    (hg : ∀ g, (cmpRead (-2 ^ 31) e).2 = some g → g.holds ι) :
    w.toInt = (cmpRead (-2 ^ 31) e).1.eval ι := by
  have := cmpRead_spec (-2 ^ 31) e hg
  have := w.isLt
  unfold HasInt at h
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem onlyIf_holds {ι : Val} {c : Option Constr} {p : Constr}
    (h : (∀ g, c = some g → g.holds ι) → p.holds ι) : (onlyIf c p).holds ι := by
  cases c with
  | none => exact h ((fun _ h => nomatch h))
  | some g =>
    simp only [onlyIf, Constr.holds, Constr.eval, Bool.or_eq_true, Bool.not_eq_true']
    cases hg : g.eval ι
    · exact Or.inl rfl
    · exact Or.inr (h fun g' h' => by cases h'; exact hg)

theorem andCond_holds {ι : Val} : ∀ {ga gb : Option Constr}, (∀ g, andCond ga gb = some g → g.holds ι) →
    (∀ g, ga = some g → g.holds ι) ∧ (∀ g, gb = some g → g.holds ι)
  | none, none, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | none, some _, h => ⟨(fun _ h => nomatch h), fun _ hg => by cases hg; exact h _ rfl⟩
  | some _, none, h => ⟨fun _ hg => by cases hg; exact h _ rfl, (fun _ h => nomatch h)⟩
  | some _, some _, h => by
    have := h _ rfl
    simp only [Constr.holds, Constr.eval, Bool.and_eq_true] at this
    exact ⟨fun _ hg => by cases hg; exact this.1, fun _ hg => by cases hg; exact this.2⟩

/-- What `ltFacts` says, from what the comparison saw: `rd` is the reading (`toNat` or `toInt`), and
    under its condition `cmpRead lo` reads a register as `rd` of its word. -/
theorem ltFacts_sound {ι : Val} {lo : Int} {rd : Word → Int}
    (hrd : ∀ (w : Word) (e : IExpr), HasInt ι w e → (∀ g, (cmpRead lo e).2 = some g → g.holds ι) →
      rd w = (cmpRead lo e).1.eval ι)
    {x y : Word} {a b : IExpr} (ha : HasInt ι x a) (hb : HasInt ι y b) :
    (rd x < rd y → (ltFacts lo a b).1.holds ι) ∧ (¬ rd x < rd y → (ltFacts lo a b).2.holds ι) := by
  unfold ltFacts
  refine ⟨fun hlt => onlyIf_holds fun hg => ?_, fun hlt => onlyIf_holds fun hg => ?_⟩ <;>
  · obtain ⟨hga, hgb⟩ := andCond_holds hg
    have h1 := hrd x a ha hga
    have h2 := hrd y b hb hgb
    simp only [Constr.holds, Constr.lt, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit]
    omega

theorem ult_iff (x y : Word) : x.ult y = true ↔ (x.toNat : Int) < y.toNat := by
  simp [BitVec.ult]

theorem slt_iff (x y : Word) : x.slt y = true ↔ x.toInt < y.toInt := by
  simp [BitVec.slt]

/-- The facts of an unsigned comparison of registers of types `a` and `b`. -/
theorem ltFacts_u {ι : Val} {x y : Word} {a b : IExpr} (ha : HasInt ι x a) (hb : HasInt ι y b) :
    (x.ult y = true → (ltFacts 0 a b).1.holds ι) ∧ (x.ult y = false → (ltFacts 0 a b).2.holds ι) := by
  have := ltFacts_sound (rd := fun w => (w.toNat : Int)) (fun w e h hg => cmpRead_toNat h hg) ha hb
  refine ⟨fun hc => this.1 ((ult_iff x y).1 hc), fun hc => this.2 fun h => ?_⟩
  rw [(ult_iff x y).2 h] at hc; cases hc

/-- The facts of a signed comparison. -/
theorem ltFacts_s {ι : Val} {x y : Word} {a b : IExpr} (ha : HasInt ι x a) (hb : HasInt ι y b) :
    (x.slt y = true → (ltFacts (-2 ^ 31) a b).1.holds ι) ∧
      (x.slt y = false → (ltFacts (-2 ^ 31) a b).2.holds ι) := by
  have := ltFacts_sound (rd := fun w => w.toInt) (fun w e h hg => cmpRead_toInt h hg) ha hb
  refine ⟨fun hc => this.1 ((slt_iff x y).1 hc), fun hc => this.2 fun h => ?_⟩
  rw [(slt_iff x y).2 h] at hc; cases hc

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
  · rename_i a b ha hb
    have hu := ltFacts_u (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩ <;>
      simp only [List.mem_singleton] at hp <;> subst hp <;> simp only [evalBr] at hc
    · exact hu.1 hc
    · exact hu.2 hc
  · rename_i a b ha hb
    have hu := ltFacts_u (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩ <;>
      simp only [List.mem_singleton] at hp <;> subst hp <;> simp only [evalBr, Bool.not_eq_true', Bool.not_eq_false'] at hc
    · exact hu.2 hc
    · exact hu.1 hc
  · rename_i a b ha hb
    have hu := ltFacts_s (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩ <;>
      simp only [List.mem_singleton] at hp <;> subst hp <;> simp only [evalBr] at hc
    · exact hu.1 hc
    · exact hu.2 hc
  · rename_i a b ha hb
    have hu := ltFacts_s (h.reg ha) (h.reg hb)
    refine ⟨fun hc p hp => ?_, fun hc p hp => ?_⟩ <;>
      simp only [List.mem_singleton] at hp <;> subst hp <;> simp only [evalBr, Bool.not_eq_true', Bool.not_eq_false'] at hc
    · exact hu.2 hc
    · exact hu.1 hc
  · simp

/-- `s` with the pc changed is still described by the same type. -/
theorem Holds.setPc {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} (h : Holds f ι0 S s ι)
    (p : Word) : Holds f ι0 S (s.setPc p) ι := h.of_regs (fun _ => rfl) rfl

/-- A type with the same registers and facts and some of the slots. -/
theorem Holds.slots_sub {f : Fn} {ι0 : Val} {S S' : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) (hr : S'.regs = S.regs) (hf : S'.facts = S.facts)
    (hd : S'.fieldsDropped = S.fieldsDropped) (hq : S'.savedWord = S.savedWord)
    (hs : ∀ p ∈ S'.slots, p ∈ S.slots) : Holds f ι0 S' s ι :=
  ⟨fun p hp => h.regs p (hr ▸ hp), fun p hp => h.facts p (hf ▸ hp), h.glob, h.prot,
    fun p hp x hx => h.slots p (hs p hp) x hx, h.spLe, fun p hp x hx => h.slotsAbove p (hs p hp) x hx,
    fun hk => h.fields (hd ▸ hk), hq.symm ▸ h.saved⟩

/-- The type after a load whose word, when `ov` gives a type, is known to have it (a stack slot, or
    (unit U18a) a field) describes the state after it. -/
theorem loadTyOf_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) (op : LdOp) (rd : Reg) (hne : rd ≠ Reg.sp) {ov : Option IExpr} {a : Word}
    (hslot : ∀ v, ov = some v → HasInt ι (loadVal op s.mem a) v) :
    ∃ ι', Holds f ι0 (f.loadTyOf S op rd ov) (s.setReg rd (loadVal op s.mem a)) ι' ∧
      ∀ x < f.fresh, ι' x = ι x := by
  unfold Fn.loadTyOf
  cases op <;> first
    | exact writeTy_holds hpf hgv h rd hne (form := .any) trivial
    | (cases hsl : ov with
       | none => exact writeTy_holds hpf hgv h rd hne (form := .any) trivial
       | some v => exact ⟨ι, h.setReg rd hne (hslot v hsl), fun _ _ => rfl⟩)

/-- The type after a load from the stack describes the state after it. -/
theorem loadTy_holds {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f ι0 S s ι) (op : LdOp) (rd : Reg) (hne : rd ≠ Reg.sp) {e : IExpr} {a : Word}
    (hslot : ∀ v, f.slotTy S e = some v → HasInt ι (read32 s.mem a) v) :
    ∃ ι', Holds f ι0 (f.loadTy S op rd e) (s.setReg rd (loadVal op s.mem a)) ι' ∧
      ∀ x < f.fresh, ι' x = ι x :=
  loadTyOf_holds hpf hgv h op rd hne (by
    intro v hv
    cases op <;> simp at hv
    exact hslot v hv)

/-- The havoc does not look at the CSRs of the plain result (unit U19c): a CSR write is invisible
    to it. -/
theorem Perm.Havoc.withCsr {P : Perm} {s s₁ s' : State} {cs : BitVec 12 → Word}
    (h : P.Havoc s { s₁ with csr := cs } s') : P.Havoc s s₁ s' := ⟨h.regs, h.pc, h.mem⟩

/-- A step that leaves sp where it was loses no byte of the stack region (`Perm.Havoc.mem_of_sp`):
    whatever the havoc makes of the result, which differs from the plain result only in the
    peripheral window, it lands where the plain result does, since the stack region misses the
    window. -/
theorem lands_havoc_of_sp {f : Fn} {ι0 : Val} {ι : Val} {P : Perm} {s s1 s0 : State}
    {outs : List (Nat × Ty)} (hsp0 : ∀ x, f.spVar = some x → ι0 x = (s0.reg Reg.sp).toNat)
    (hstk : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x ∧ ¬ P.shMem x)
    (hfc : f.FieldsClear ι0 s0 P)
    (hsp : s1.reg Reg.sp = s.reg Reg.sp) (h : Lands f ι0 ι s1 outs) :
    ∀ s', P.Havoc s s1 s' → Lands f ι0 ι s' outs := by
  intro s' hh
  obtain ⟨p, hp, hpc, ι', h', hι'⟩ := h
  exact ⟨p, hp, hh.pc.trans hpc, ι', h'.havoc_io hh hsp hsp0 hstk hio hfc, hι'⟩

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

private theorem romFrameSucc_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State} {P : Perm} {k : Nat}
    {d : Decoded} {p : Nat × Ty} (hev : f.entry.toNat % 2 = 0) (h : Holds f ι0 S s ι)
    (hpc : s.pc = f.pcOf k) (hs : f.romFrameSucc k S d = some p) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧
      s1.reg Reg.sp = s.reg Reg.sp ∧ Lands f ι0 ι s1 [p] := by
  unfold Fn.romFrameSucc at hs
  split at hs
  · rename_i hrom
    have hstart : f.start = 0 := hrom.1
    cases hi : d.instr <;> simp only [hi] at hs <;> try contradiction
    case jal rd off =>
      split at hs
      · rename_i hguard
        obtain ⟨hrd, hk, hlen, -⟩ := hguard
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
        subst rd k
        have he : s.pc = f.entry := by simpa [Fn.pcOf, Fn.origin, hstart] using hpc
        have ht : s.pc + off.signExtend 32 = f.pcOf j := by rw [hpc]; exact (Fn.target_sound hj).1
        have hv : HasInt ι (f.entry + 4) (.lit ((f.entry + 4).toNat : Int)) := by simp [HasInt]
        refine ⟨trivial, (s.setReg 5 (f.entry + 4)).setPc (f.pcOf j), ?_, ?_,
          ⟨_, List.mem_singleton_self _, rfl, ι, (h.setReg 5 (by decide) hv).setPc _, fun _ _ => rfl⟩⟩
        · change jumpTo (s.setReg 5 (s.pc + BitVec.ofNat 32 d.len)) (s.pc + off.signExtend 32) = _
          rw [ht, he, hlen]
          simp [jumpTo, Fn.pcOf_aligned hev j]
        · rw [State.reg_setPc]; exact State.reg_setReg_ne s (by decide) _
      · cases hs
    case jalr rd rs off =>
      split at hs
      · rename_i hguard
        obtain ⟨hrd, hrs, hoff, -, hc⟩ := hguard
        cases hs
        subst rd rs off
        have hv : HasInt ι (f.entry + 4) (.lit ((f.entry + 4).toNat : Int)) := by simp [HasInt]
        have ht : s.reg 5 = f.pcOf 2 := by
          simpa [Fn.pcOf, Fn.origin, hstart] using
            (hasInt_of_litOf (fun _ _ hr => h.reg hr) hc).word_eq hv
        have hal := Fn.pcOf_aligned hev 2
        refine ⟨trivial, s.setPc (f.pcOf 2), ?_, rfl,
          ⟨_, List.mem_singleton_self _, rfl, ι, h.setPc _, fun _ _ => rfl⟩⟩
        have htarget : (s.reg 5 + (0 : BitVec 12).signExtend 32) &&& ~~~1 = f.pcOf 2 := by
          have hz : (0 : BitVec 12).signExtend 32 = 0 := by decide
          simpa [ht, hz] using and_clear (f.pcOf 2) hal
        simp only [exec, State.setReg, htarget, jumpTo]
        simp [hal]
      · cases hs
  · cases hs

private theorem jumpValues_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State}
    (h : Holds f ι0 S s ι) {e : IExpr} {values : List Int}
    (hv : Fn.jumpValues (f.bounds S) e = some values) : e.eval ι ∈ values := by
  unfold Fn.jumpValues at hv
  cases ht : e.terms with
  | nil =>
    rw [ht] at hv
    cases hv
    simp [IExpr.eval, ht]
  | cons t ts =>
    rw [ht] at hv
    cases ts with
    | cons _ _ => cases hv
    | nil =>
      obtain ⟨a, x⟩ := t
      cases hb : Interval.interval (f.bounds S) (.var x) with
      | none => simp [hb] at hv
      | some bounds =>
        obtain ⟨lo, hi⟩ := bounds
        simp only [hb, bind, Option.bind] at hv
        split at hv
        · cases hv
          have hb' := Interval.interval_sound h.bounds_valid hb
          simp [IExpr.eval, IExpr.var] at hb'
          change e.eval ι ∈ List.map _ _
          apply List.mem_map.2
          refine ⟨(ι x - lo).toNat, List.mem_range.2 (by omega), ?_⟩
          have hx : lo + ((ι x - lo).toNat : Int) = ι x := by omega
          rw [hx]
          simp [IExpr.eval, ht]
        · cases hv

private theorem mapM_mem {α β : Type} {g : α → Option β} {xs : List α} {ys : List β}
    {x : α} (h : xs.mapM g = some ys) (hx : x ∈ xs) :
    ∃ y ∈ ys, g x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ha : g a <;> cases ht : as.mapM g <;>
      simp [List.mapM_cons, Option.bind_eq_bind, ha, ht] at h
    subst ys
    rcases List.mem_cons.1 hx with rfl | hm
    · exact ⟨_, List.mem_cons_self .., ha⟩
    · obtain ⟨y, hy, hg⟩ := ih ht hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hg⟩

private theorem indirectJumpSuccs_sound {f : Fn} {ι0 ι : Val} {S : Ty} {s : State}
    {P : Perm} {k : Nat} {d : Decoded} {outs : List (Nat × Ty)}
    (hev : f.entry.toNat % 2 = 0) (h : Holds f ι0 S s ι)
    (hs : f.indirectJumpSuccs (f.bounds S) k S d.instr = some outs) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧
      s1.reg Reg.sp = s.reg Reg.sp ∧ Lands f ι0 ι s1 outs := by
  cases hi : d.instr <;> simp only [hi, Fn.indirectJumpSuccs] at hs <;> try contradiction
  case jalr rd rs off =>
    split at hs
    · contradiction
    · rename_i hrd
      have hzero : rd = 0 := by simpa using hrd
      subst rd
      cases hr : S.reg rs with
      | none => simp [hr] at hs
      | some e =>
        cases hv : Fn.jumpValues (f.bounds S) e with
        | none => simp [hr, hv] at hs
        | some values =>
          simp only [hr, hv, bind, Option.bind] at hs
          obtain ⟨p, hm, hg⟩ := mapM_mem hs (jumpValues_sound h hv)
          obtain ⟨j, hj, hp⟩ := Option.map_eq_some_iff.1 hg
          have ht := (Fn.target_sound hj).1
          rw [BitVec.add_comm (f.pcOf k), BitVec.sub_add_cancel] at ht
          have hw : s.reg rs = BitVec.ofInt 32 (e.eval ι) := by
            apply BitVec.eq_of_toNat_eq
            have hval := h.reg hr
            unfold HasInt at hval
            rw [BitVec.toNat_ofInt]
            have := (s.reg rs).isLt
            omega
          rw [← hw] at ht
          have hal := Fn.pcOf_aligned hev j
          refine ⟨trivial, s.setPc (f.pcOf j), ?_, rfl, ⟨(j, S), ?_, rfl, ι,
            h.setPc _, fun _ _ => rfl⟩⟩
          · change jumpTo s ((s.reg rs + off.signExtend 32) &&& ~~~1) = _
            rw [ht]
            simp [jumpTo, hal]
          · exact hp ▸ hm

theorem rememberWord_sound {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (hs : f.sigOk = true) (h : Holds f ι0 S s ι) {a : Word} {e : IExpr}
    (ha : HasInt ι a e) (w : Nat) (r : Reg) :
    f.Saved ι0 (writeLE s.mem a (s.reg r).toNat w) (f.rememberWord S e w r) := by
  intro p hp
  unfold Fn.rememberWord at hp
  split at hp
  · rename_i hw
    subst w
    cases hr : S.reg r with
    | none => simp [hr] at hp
    | some v =>
      simp only [hr, Option.bind_some] at hp
      split at hp
      · rename_i hone
        cases hp
        obtain ⟨hv, hex⟩ := (Bool.and_eq_true _ _).mp hone
        have hv' : ∀ y ∈ v.vars, y ∈ f.sig.params := by simpa using hv
        obtain ⟨b, hb, hh⟩ := List.any_eq_true.mp hex
        obtain ⟨_, x, hk, _, _, _, hx, _⟩ := cap_shape hs hb
        rw [hk] at hh
        obtain ⟨fl, hfl, he⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hh).2
        have he : e = Fn.fieldAt x fl := of_decide_eq_true he
        subst e
        have ep (j : Val) (hj : ∀ y ∈ f.sig.params, ι0 y = j y) :
            (Fn.fieldAt x fl).eval ι0 = (Fn.fieldAt x fl).eval j := by
          simp only [Fn.fieldAt, IExpr.eval_add, IExpr.eval_lit, eval_params hx hj]
        have hi : ∀ y ∈ f.sig.params, ι0 y = ι y := fun y hy => (h.prot y (param_protected hy)).symm
        have heq : BitVec.ofInt 32 ((Fn.fieldAt x fl).eval ι0) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [ep ι hi, BitVec.toNat_ofInt]
          unfold HasInt at ha
          have := a.isLt
          omega
        constructor
        · intro i hi
          exact ⟨b, hb, x, hk, fl, hfl, i, hi, by simp [fieldAddr, Fn.fieldAt]⟩
        · intro j hj
          refine ⟨ep j hj, ?_⟩
          simp only [heq, read32_writeLE_self]
          exact (h.reg hr).of_eq (eval_params hv' (fun y hy => (hi y hy).symm.trans (hj y hy)))
      · cases hp
  · cases hp

theorem succsUsing_sound {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι ιp : Val} {P : Perm} {k : Nat}
    (hsig : f.sigOk = true) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr))
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hwclear : ∀ r ∈ P.wr, ∀ x, r.mem x → ¬ (Spec.stackRegion s0 f.sig.stack).mem x)
    (hstkio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x ∧ ¬ P.shMem x)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) (hev : f.entry.toNat % 2 = 0)
    (hfc : f.FieldsClear ι0 s0 P) {F : TokFp} (hsep : Separated ιp F f.sig.entryCaps)
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) {d : Decoded} (hlen : d.len = 2 ∨ d.len = 4)
    (hnc : d.instr.effect ≠ Effect.call)
    {field : Nat → LdOp → Reg → IExpr → Option IExpr}
    (hfield : ∀ next op rd e v a, field next op rd e = some v →
      HasInt ι a e → HasInt ι (loadVal op s.mem a) v)
    {outs : List (Nat × Ty)} (hs : f.succsUsing (f.bounds S) k S d field = some outs) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧ P.spOk (s1.reg Reg.sp) ∧
      ∀ s', P.Havoc s s1 s' → Lands f ι0 ι s' outs := by
  have hsp0 : ∀ x, f.spVar = some x → ι0 x = (s0.reg Reg.sp).toNat := fun x hx =>
    (h.prot x (spVar_protected hx)).symm.trans (hsp x hx)
  unfold Fn.succsUsing Fn.plan at hs
  split at hs
  · cases hs
  cases he : d.instr.effect with
  | write rd form =>
    rw [he] at hs
    obtain ⟨hok, v, cs, hex, hval⟩ := write_sound (P := P) h he d.len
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
          · simp only [hc, and_self, decide_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hs
            subst hs
            have h1 := h.slots_sub (S' := { S with
              slots := S.slots.filter fun p => decide (c ≤ p.1) }) rfl rfl rfl rfl (fun p hp =>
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
              have hv := Form.ty_sound (fun r e hr => h.reg hr) hval hf
              unfold HasInt at hv
              rw [State.reg_setReg_self s (by decide) v]
              have hx0 := hsp x' hx
              have hlt := (s0.reg Reg.sp).isLt
              have hvl := v.isLt
              obtain ⟨hc1, hc2⟩ := hc
              refine ⟨⟨by omega, by omega⟩, fun q hq => ?_⟩
              have : c ≤ q.1 := by simpa using (List.mem_filter.1 hq).2
              omega
            have h2 := h1.setReg_gen Reg.sp (Form.ty_sound (fun r e hr => h.reg hr) hval hf) hnew
            have hspok : P.spOk (((s.setReg Reg.sp v).setPc (s.pc + BitVec.ofNat 32 d.len)).reg
                Reg.sp) := by
              obtain ⟨x, hx⟩ := hspv
              have h1 := (hnew x hx).1.1
              have h1' := (hnew x hx).1.2
              have h2 := hsp x hx
              rw [State.reg_setPc]
              exact Spec.spOk_of_bounds hstkP hstkle (by omega) (by omega)
            refine ⟨hok, _, hex, hspok, fun s' hh' => ?_⟩
            have hh := hh'.withCsr
            refine ⟨_, List.mem_singleton_self _, ?_, ι, ?_, fun _ _ => rfl⟩
            · rw [hh.pc]
              simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
            · -- the bytes that cross the new sp are not those of a kept slot
              refine (h2.setPc _).havoc hh (fun q hq x hx i hi => ?_) (fun y hy =>
                ⟨fun hl => (hfc y hy).1 (hstkP ▸ hl.1.1), fun hg => (hfc y hy).1 (hstkP ▸ hg.2.1),
                  (hfc y hy).2.1, (hfc y hy).2.2⟩)
              obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
              have hq2' : c ≤ q.1 := by simpa using hq2
              obtain ⟨r1, r2, -⟩ := h.slots q hq1 x hx
              obtain ⟨hmem, hbyte⟩ := slot_mem (hsp x hx) hstkle r1 r2 hi
              refine ⟨fun hl => ?lost, fun hg => ?gained, (hstkio _ hmem).1, (hstkio _ hmem).2⟩
              case gained =>
                -- lowering: a kept slot was at or above the old sp, so it is not gained
                exact hg.1 ⟨by rw [hstkP]; exact hmem, by have := h.slotsAbove q hq1 x hx; omega⟩
              obtain ⟨x', hx', hev⟩ := offOf_sound hoff ι
              have hx'x : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
              subst hx'x
              have hv := Form.ty_sound (fun r e hr => h.reg hr) hval hf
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
    · simp only [hrd, ↓reduceIte, Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨ι', h', hlow⟩ := writeTy_holds hpf hgv h rd hrd hval
      have hs1 : ((s.setReg rd v).setPc (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
        rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
      refine ⟨hok, _, hex, spOk_same hstkP hstkle h hsp hspv hs1, fun s' hh => lands_havoc_of_sp hsp0 hstkle hstkio
        hfc hs1 ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩ s' hh.withCsr⟩
      simp only [State.setPc, hpc]
      exact Fn.pcOf_len k hlen
  | branch op rs1 rs2 off =>
    rw [he] at hs
    simp only [Option.map_map, Function.comp_def] at hs
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨off', hi, rfl⟩ := effect_branch he
    obtain ⟨htj, hjlt⟩ := Fn.target_sound hj
    have hfb := brFacts_sound h op rs1 rs2
    rw [hi]
    refine ⟨trivial, ?_⟩
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · have hal : aligned (s.pc + off'.signExtend 32) 2 := by
        rw [hpc, htj]; exact Fn.pcOf_aligned hev j
      refine ⟨s.setPc (s.pc + off'.signExtend 32), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
        ⟨_, List.mem_cons_self .., ?_, _, ((h.addFacts (hfb.1 hb)).setPc _), fun _ _ => rfl⟩⟩
      · simp [exec, hb, jumpTo, hal]
      · simp only [State.setPc, hpc, htj]
    · have hb' : evalBr op (s.reg rs1) (s.reg rs2) = false := by simpa using hb
      refine ⟨s.setPc (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
        ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_, _,
        ((h.addFacts (hfb.2 hb')).setPc _), fun _ _ => rfl⟩⟩
      · simp [exec, hb']
      · simp only [State.setPc, hpc]; exact Fn.pcOf_len k hlen
  | jump off =>
    rw [he] at hs
    simp only [Option.map_map, Function.comp_def] at hs
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨off', hi, rfl⟩ := effect_jump he
    obtain ⟨htj, hjlt⟩ := Fn.target_sound hj
    have hal : aligned (s.pc + off'.signExtend 32) 2 := by
      rw [hpc, htj]; exact Fn.pcOf_aligned hev j
    rw [hi]
    refine ⟨trivial, s.setPc (s.pc + off'.signExtend 32), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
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
      simp only [hra] at hs
      by_cases hrd : rd = Reg.sp
      · simp [hrd] at hs
      · simp only [hrd, ↓reduceIte] at hs
        have hw : 0 < op.width := by cases op <;> simp [LdOp.width]
        cases hm : f.access (f.bounds S) S (a.add (.lit off.toInt)) op.width false with
        | none => simp [hm] at hs
        | some kind =>
          have hm' := access_spec h hsp hal hstkle hw hm
          cases kind with
          | borrow =>
            simp only [hm, Option.map_some, Option.some.injEq] at hs
            subst hs
            obtain ⟨hok, hal⟩ := load_sound_of_access hsig h hι (fun b hb x hk => (hP b hb x hk).1) hra hm'
            obtain ⟨ι', h', hlow⟩ := loadTyOf_holds hpf hgv h op rd hrd (a := ea s rs1 off)
              (ov := field (k + d.len / 2) op rd (a.add (.lit off.toInt)))
              (fun v hv => hfield _ _ _ _ v _ hv (hasInt_add (h.reg hra) (hasInt_signExtend ι off)))
            rw [hi]
            have hs1 : ((s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
                (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
              rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
            refine ⟨hok, (s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc (s.pc + BitVec.ofNat 32 d.len),
              ?_, spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hsp0 hstkle hstkio hfc hs1
                ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
            · simp [exec, hal]
            · simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
          | stack =>
            simp only [hm, Option.map_some, Option.some.injEq] at hs
            subst hs
            obtain ⟨hok, hal', hslot⟩ := load_stack_sound_of_access hstkP h hsp hstkle hra hm'
            obtain ⟨ι', h', hlow⟩ := loadTy_holds hpf hgv h op rd hrd hslot
            rw [hi]
            have hs1 : ((s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
                (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
              rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
            refine ⟨hok, (s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc (s.pc + BitVec.ofNat 32 d.len),
              ?_, spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hsp0 hstkle hstkio hfc hs1
                ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
            · simp [exec, hal']
            · simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
          | io =>
            simp only [hm, Option.map_some, Option.some.injEq] at hs
            subst hs
            obtain ⟨hok, hal'⟩ := ioload_sound_of_access (P := P) (rd := rd) h hra hm'
            obtain ⟨ι', h', hlow⟩ := writeTy_holds hpf hgv h rd hrd (form := .any)
              (v := loadVal op s.mem (ea s rs1 off)) trivial
            rw [hi]
            have hs1 : ((s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
                (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
              rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
            refine ⟨hok, (s.setReg rd (loadVal op s.mem (ea s rs1 off))).setPc
              (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv hs1,
              lands_havoc_of_sp hsp0 hstkle hstkio hfc hs1
                ⟨_, List.mem_singleton_self _, ?_, ι', h'.setPc _, hlow⟩⟩
            · simp [exec, hal']
            · simp only [State.setPc, hpc]
              exact Fn.pcOf_len k hlen
  | store op rs1 rs2 off =>
    rw [he] at hs
    dsimp only at hs
    have hi := effect_store he
    cases hra : S.reg rs1 with
    | none => rw [hra] at hs; cases hs
    | some a =>
      simp only [hra] at hs
      have hw : 0 < op.width := by cases op <;> simp [StOp.width]
      cases hm : f.access (f.bounds S) S (a.add (.lit off.toInt)) op.width true with
      | none => simp [hm] at hs
      | some kind =>
        have hm' := access_spec h hsp hal hstkle hw hm
        cases kind with
        | borrow =>
          simp only [hm, Option.map_some, Option.some.injEq] at hs
          subst hs
          obtain ⟨hwr, hal'⟩ := store_sound_of_access hsig h hι (fun b hb x hk hm => (hP b hb x hk).2 hm) hra hm'
          have hok : InstrOk P (.store op rs1 rs2 off) s := Or.inl fun i hi => Or.inl (hwr i hi)
          have hout : ∀ j, j < op.width → ¬ (Spec.stackRegion s0 f.sig.stack).mem (ea s rs1 off + BitVec.ofNat 32 j) := by
            intro j hj hm
            obtain ⟨r, hr, hrm⟩ := hwr j hj
            exact hwclear r hr _ hrm hm
          have hH := h.store_out (s' := (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
              (s.pc + BitVec.ofNat 32 d.len)) hsp hstkle (fun _ => rfl) (a := ea s rs1 off)
              (v := (s.reg rs2).toNat) (w := op.width) rfl hout _ (fun hd =>
                store_fields_of_access hsig h hsep hι hra (hd ▸ hm')) _
                (rememberWord_sound hsig h (hasInt_add (h.reg hra) (hasInt_signExtend ι off)) op.width rs2)
          rw [hi]
          refine ⟨hok, (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
            (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
            ⟨_, List.mem_singleton_self _, ?_, ι, hH, fun _ _ => rfl⟩⟩
          · simp [exec, hal']
          · simp only [State.setPc, hpc]
            exact Fn.pcOf_len k hlen
        | stack =>
          simp only [hm, Option.map_some, Option.some.injEq] at hs
          subst hs
          obtain ⟨hok, hal', hH⟩ := store_stack_sound_of_access (s' := (s.setMem (writeLE s.mem (ea s rs1 off)
            (s.reg rs2).toNat op.width)).setPc (s.pc + BitVec.ofNat 32 d.len)) hstkP h hsp hstkle
            hra hm' (fun _ => rfl) rfl (fun y hy => (hfc y hy).1)
          rw [hi]
          refine ⟨hok, (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
            (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
            ⟨_, List.mem_singleton_self _, ?_, ι, hH, fun _ _ => rfl⟩⟩
          · simp [exec, hal']
          · simp only [State.setPc, hpc]
            exact Fn.pcOf_len k hlen
        | io =>
          simp only [hm, Option.map_some, Option.some.injEq] at hs
          subst hs
          obtain ⟨hok, hal', hwin⟩ := iostore_sound_of_access (P := P) (rs2 := rs2) h hra hm'
          have hout : ∀ j, j < op.width → ¬ (Spec.stackRegion s0 f.sig.stack).mem (ea s rs1 off + BitVec.ofNat 32 j) :=
            fun j hj hm => (hstkio _ hm).1 (hwin j hj)
          have hH := h.store_out (s' := (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
              (s.pc + BitVec.ofNat 32 d.len)) hsp hstkle (fun _ => rfl) (a := ea s rs1 off)
              (v := (s.reg rs2).toNat) (w := op.width) rfl hout false
              (fun _ j hj hy => (hfc _ hy).2.1 (hwin j hj)) none (fun _ hp => nomatch hp)
          rw [Bool.or_false] at hH
          rw [hi]
          refine ⟨hok, (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc
            (s.pc + BitVec.ofNat 32 d.len), ?_, spOk_same hstkP hstkle h hsp hspv rfl, lands_havoc_of_sp hsp0 hstkle hstkio hfc rfl
            ⟨_, List.mem_singleton_self _, ?_, ι, hH, fun _ _ => rfl⟩⟩
          · simp [exec, hal']
          · simp only [State.setPc, hpc]
            exact Fn.pcOf_len k hlen
  | call => exact absurd he hnc
  | auipc rd imm =>
    rw [he] at hs
    have hi := effect_auipc he
    by_cases hrd : rd = Reg.sp
    · simp [hrd] at hs
    · simp only [hrd, ↓reduceIte, Option.map_some, Option.some.injEq] at hs
      subst hs
      rw [hi]
      have hv : HasInt ι (s.pc + imm.setWidth 32 <<< 12)
          (.lit ((f.pcOf k + imm.setWidth 32 <<< 12).toNat : Int)) := by
        rw [hpc]; simp [HasInt, IExpr.eval_lit]
      have hs1 : ((s.setReg rd (s.pc + imm.setWidth 32 <<< 12)).setPc
          (s.pc + BitVec.ofNat 32 d.len)).reg Reg.sp = s.reg Reg.sp := by
        rw [State.reg_setPc]; exact State.reg_setReg_ne s (Ne.symm hrd) _
      refine ⟨trivial, (s.setReg rd (s.pc + imm.setWidth 32 <<< 12)).setPc (s.pc + BitVec.ofNat 32 d.len),
        by simp [exec], spOk_same hstkP hstkle h hsp hspv hs1, lands_havoc_of_sp hsp0 hstkle hstkio hfc hs1
          ⟨_, List.mem_singleton_self _, ?_, ι, (h.setReg rd hrd hv).setPc _, fun _ _ => rfl⟩⟩
      simp only [State.setPc, hpc]
      exact Fn.pcOf_len k hlen
  | ret => rw [he] at hs; cases hs
  | reject =>
    rw [he] at hs
    cases hp : f.romFrameSucc k S d with
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hs
      subst outs
      obtain ⟨hok, s1, hex, hsp1, hl⟩ := romFrameSucc_sound (P := P) hev h hpc hp
      exact ⟨hok, s1, hex, spOk_same hstkP hstkle h hsp hspv hsp1,
        lands_havoc_of_sp hsp0 hstkle hstkio hfc hsp1 hl⟩
    | none =>
      simp only [hp, Option.map_map, Function.comp_def] at hs
      obtain ⟨next, hn, rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨hok, s1, hex, hsp1, hl⟩ := indirectJumpSuccs_sound (P := P) hev h hn
      exact ⟨hok, s1, hex, spOk_same hstkP hstkle h hsp hspv hsp1,
        lands_havoc_of_sp hsp0 hstkle hstkio hfc hsp1 hl⟩

theorem succs_sound {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι ιp : Val} {P : Perm} {k : Nat}
    (hsig : f.sigOk = true) (hι : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hP : ∀ b ∈ f.sig.borrow, ∀ x, b.cap.kind = .bytes x →
      BytesCap.region ιp x ∈ P.rd ++ P.wr ∧ (x.mode = .rw → BytesCap.region ιp x ∈ P.wr))
    (hstkP : P.stk = Spec.stackRegion s0 f.sig.stack)
    (hwclear : ∀ r ∈ P.wr, ∀ x, r.mem x → ¬ (Spec.stackRegion s0 f.sig.stack).mem x)
    (hstkio : ∀ x, (Spec.stackRegion s0 f.sig.stack).mem x → ¬ ioMem x ∧ ¬ P.shMem x)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hal : aligned (s0.reg Reg.sp) 16) (hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars) (hev : f.entry.toNat % 2 = 0)
    (hfc : f.FieldsClear ι0 s0 P) {F : TokFp} (hsep : Separated ιp F f.sig.entryCaps)
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k) {d : Decoded} (hlen : d.len = 2 ∨ d.len = 4)
    (hnc : d.instr.effect ≠ Effect.call)
    {outs : List (Nat × Ty)} (hs : f.succs k S d = some outs) :
    InstrOk P d.instr s ∧ ∃ s1, exec d.instr d.len s = some s1 ∧ P.spOk (s1.reg Reg.sp) ∧
      ∀ s', P.Havoc s s1 s' → Lands f ι0 ι s' outs :=
  succsUsing_sound hsig hι hP hstkP hwclear hstkio hsp hal hstkle hspv hpf hgv hev hfc hsep h hpc hlen hnc
    (fun _ _ _ _ _ _ hv ha => fieldLoadTy_sound hsig h hv ha) hs

theorem borrowChoice_ok {f : Fn} {bs : List Interval.Bound} {S : Ty} {next : Nat}
    {op : LdOp} {rd : Reg} {e : IExpr} {accept : Nat × Ty → Bool} {v : Option IExpr}
    (h : f.borrowChoice bs S next op rd e accept = some v) :
    accept (next, f.loadTyOf S op rd v) = true := by
  unfold Fn.borrowChoice at h
  dsimp only at h
  repeat' (split at h)
  all_goals simp_all [Bool.and_eq_true]

theorem borrowChoice_field {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {next : Nat} {op : LdOp} {rd : Reg} {e v : IExpr}
    {accept : Nat × Ty → Bool}
    (hv : f.borrowChoice (f.bounds S) S next op rd e accept = some (some v)) {a : Word}
    (ha : HasInt ι a e) : HasInt ι (loadVal op s.mem a) v := by
  have fast (hf : f.fieldTyFast (f.bounds S) S e = some v) := fieldTyFast_sound hs h hf ha
  have slow (hf : f.fieldTy S e = some v) := fieldTy_sound hs h hf ha
  have narrow (hf : f.narrowFieldTy S op e = some v) := narrowFieldTy_sound hs h hf ha
  unfold Fn.borrowChoice at hv
  dsimp only at hv
  repeat' (split at hv)
  all_goals simp_all [Bool.and_eq_true, loadVal, read32]

theorem succsChecked_spec {f : Fn} {k : Nat} {S : Ty} {d : Decoded}
    {outs : List (Nat × Ty)} {accept : Nat × Ty → Bool}
    (h : f.succsChecked k S d accept = some outs) :
    f.succsUsing (f.bounds S) k S d (fun next op rd e =>
      (f.borrowChoice (f.bounds S) S next op rd e accept).getD none) = some outs ∧
      ∀ p ∈ outs, accept p = true := by
  unfold Fn.succsChecked at h
  dsimp only at h
  unfold Fn.succsUsing
  split at h
  · cases h
  · rename_i result hp
    split at h
    · cases h
      rw [hp]
      exact ⟨rfl, List.all_eq_true.mp ‹_›⟩
    · cases h
  · rename_i next op rd e hp
    cases hc : f.borrowChoice (f.bounds S) S next op rd e accept with
    | none => simp [hc] at h
    | some v =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst outs
      rw [hp]
      exact ⟨by simp [hc], by simpa using borrowChoice_ok hc⟩

theorem chosenField_sound {f : Fn} (hs : f.sigOk = true) {ι0 : Val} {S : Ty} {s : State} {ι : Val}
    (h : Holds f ι0 S s ι) {accept : Nat × Ty → Bool} :
    ∀ next op rd e v a, (f.borrowChoice (f.bounds S) S next op rd e accept).getD none = some v →
      HasInt ι a e → HasInt ι (loadVal op s.mem a) v := by
  intro next op rd e v a hv ha
  cases hc : f.borrowChoice (f.bounds S) S next op rd e accept
  · simp [hc] at hv
  · simp [hc] at hv
    exact borrowChoice_field hs h (hc.trans (congrArg some hv)) ha


end NoCompiler.RV32
