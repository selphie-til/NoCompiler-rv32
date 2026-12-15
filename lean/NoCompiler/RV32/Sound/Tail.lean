import NoCompiler.RV32.Sound.Ret
import NoCompiler.RV32.Sound.Call

/-
Tail calls (unit U12, docs/rv32/u12-tail.md): what `Fn.tailOk` gives the proof. The jump (`jal x0`
or `jalr x0`) links nothing, so the callee is entered with this function's entry ra; `keptOk` puts
sp, gp, tp and s0 to s11 back at their entry values too. The callee returns to this function's
caller with the callee-saved registers as they were at the jump, so as at this function's entry, and
with its exit conditions, from which `exitOk` derives this function's: the callee's return is this
function's (`Spec.Done`). (Units U15b, U22a) The callee's borrows are lent as at a call (`Fn.lendOk`,
`LendCtx.enter`); (unit U22b) so are fields: the callee's hold on entry, and only fields kept by the loan must hold
when the callee returns (`LendCtx.callee_fields`, `LendCtx.fields_kept`). (Unit U22c) No
range of the stack is lent at a tail call (`lendOk` with `stk` false): at the jump sp is back at the
entry sp, so there is no slot (`slots_nil`), and the caller's frame is gone when the callee runs.
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- (unit U22c) Where sp is back at the entry sp, a type has no slot: a slot lies below the entry sp
    and not below sp (`Holds.slotsAbove`). -/
theorem slots_nil {f : Fn} {ι0 : Val} {S : Ty} {s s0 : State} {ι : Val} (h : Holds f ι0 S s ι)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat) (hspv : ∃ x, f.spVar = some x)
    (hsp0 : s.reg Reg.sp = s0.reg Reg.sp) : { S with slots := [] } = S := by
  obtain ⟨x, hx⟩ := hspv
  cases hsl : S.slots with
  | nil => rcases S with ⟨a, b, c, d⟩; simp only at hsl; rw [hsl]
  | cons p l =>
    have hp : p ∈ S.slots := by rw [hsl]; exact List.mem_cons_self ..
    obtain ⟨-, r2, -⟩ := h.slots p hp x hx
    have ha := h.slotsAbove p hp x hx
    rw [hsp0, hsp x hx] at ha
    omega

/-- The instructions `tailOk` accepts: `jal x0` and `jalr x0`. -/
theorem tail_shape {f : Fn} {k : Nat} {S : Ty} {i : Instr} (h : f.tailOk k S i = true) :
    (∃ off, i = .jal 0 off) ∨ ∃ rs1 off, i = .jalr 0 rs1 off := by
  unfold Fn.tailOk at h
  rw [Bool.and_eq_true] at h
  have h := ((Bool.and_eq_true _ _).mp h.1).1
  cases i with
  | jal rd off =>
    simp only [decide_eq_true_eq] at h
    exact .inl ⟨off, by rw [h]⟩
  | jalr rd rs1 off =>
    simp only [decide_eq_true_eq] at h
    exact .inr ⟨rs1, off, by rw [h]⟩
  | _ => cases h

/-- A jump without link goes to the target `callTarget` computes and changes nothing else. -/
theorem tail_exec {f : Fn} {ι0 : Val} {S : Ty} {s : State} {ι : Val} {k : Nat} {i : Instr} {len : Nat}
    (h : Holds f ι0 S s ι) (hpc : s.pc = f.pcOf k)
    (hi : (∃ off, i = .jal 0 off) ∨ ∃ rs1 off, i = .jalr 0 rs1 off) {t : Word}
    (hT : f.callTarget k S i = some t) (ht : t.toNat % 2 = 0) :
    exec i len s = some (s.setPc t) := by
  rcases hi with ⟨off, rfl⟩ | ⟨rs1, off, rfl⟩
  · simp only [Fn.callTarget, Option.some.injEq] at hT
    simp only [exec, State.setReg, jumpTo, hpc, hT, ↓reduceIte]
    rw [if_pos (by unfold aligned; exact ht)]
  · simp only [Fn.callTarget] at hT
    cases hr : S.reg rs1 with
    | none => rw [hr] at hT; cases hT
    | some e =>
      rw [hr] at hT
      simp only [Option.bind_some] at hT
      split at hT
      · rename_i hte
        simp only [Option.some.injEq] at hT
        have hv := h.reg hr
        have hnil : e.terms = [] := List.isEmpty_iff.1 hte
        have hw : s.reg rs1 = BitVec.ofInt 32 e.const := by
          apply BitVec.eq_of_toNat_eq
          unfold HasInt at hv
          have : e.eval ι = e.const := by simp [IExpr.eval, hnil]
          rw [this] at hv
          rw [BitVec.toNat_ofInt]
          have := (s.reg rs1).isLt
          omega
        simp only [exec, State.setReg, jumpTo, hw, hT, ↓reduceIte]
        rw [if_pos (by unfold aligned; exact ht)]
      · cases hT

/-- **A tail call.** From a state the point's type describes, the jump `tailOk` accepts enters a
    callee of the table, which is verified and whose stack the caller's holds; every way the callee
    returns is a way this function returns (`Spec.Done`), outside its region. (Unit U20c) Every way
    the callee reaches one of its stops is a way this function reaches one of its own, outside `D`.
    (Unit U23c) The jump steps, and from the callee's entry the run, stated by `R` (`Runs`), goes on
    as the callee allows (`CalleeRuns`). -/
theorem tail_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp} {S : Ty}
    {s s0 : State} {ι : Val} {k : Nat} {d : Decoded}
    (hst : f.structOk = true) (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (hfc : f.FieldsClear (f.entryVal ιp s0) s0 ((Sig.spec f.sig T).perm (ιp, F) s0))
    (h : Holds f (f.entryVal ιp s0) S s ι) (hpc : s.pc = f.pcOf k) (hf : c.fetch s.pc = some d)
    (hd : InD D s) {R : (State → Prop) → State → Prop}
    (hR : Runs c ((Sig.spec f.sig T).perm (ιp, F) s0) D R)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, CalleeRuns R ((Sig.spec f.sig T).perm (ιp, F) s0) Dg t (Sig.spec g T) Sg ∧
        ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (htl : f.tailOk k S d.instr = true) :
    InD D s ∧ (∃ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s') ∧
      ∀ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s' →
        R (fun s2 => ¬ InD D s2 ∧ (Sig.spec f.sig T).DoneOrStop f.stops (ιp, F) s0 s2) s' := by
  have hshape := tail_shape htl
  have hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat := hpre.2.2.2.2.2.1
  unfold Fn.tailOk at htl
  rw [Bool.and_eq_true] at htl
  obtain ⟨hh, htl⟩ := htl

  rcases hT : f.callTarget k S d.instr with _ | t
  · rw [hT] at htl; cases htl
  rw [hT] at htl
  dsimp only at htl
  rcases hL : f.callees.lookup t with _ | ⟨g, Dg⟩
  · rw [hL] at htl; cases htl
  rw [hL] at htl
  dsimp only at htl
  rcases hI : f.callInst S g with _ | θ
  · rw [hI] at htl; cases htl
  rw [hI] at htl
  dsimp only at htl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htl
  obtain ⟨⟨⟨⟨⟨⟨⟨hsig, hcov⟩, ht⟩, hgs⟩, hinr⟩, hgpre⟩, hkept⟩, hexit⟩ := htl
  have hok := calleeSigOk_spec hsig
  obtain ⟨⟨Sg, hrun, hSg⟩, hsub⟩ := hcalls t g Dg hL
  have hk0 := kept_eq hst h hkept
  have hra : s.reg Reg.ra = s0.reg Reg.ra := hk0 _ (List.mem_cons_self ..)
  have hsp0 : s.reg Reg.sp = s0.reg Reg.sp := hk0 _ (by decide)
  have hex := tail_exec (len := d.len) h hpc hshape hT ht
  have hin1 : InstrOk ((Sig.spec f.sig T).perm (ιp, F) s0) d.instr s := by
    rcases hshape with ⟨off, hi⟩ | ⟨rs1, off, hi⟩ <;> rw [hi] <;> trivial
  have hspok : ((Sig.spec f.sig T).perm (ιp, F) s0).spOk ((s.setPc t).reg Reg.sp) :=
    spOk_same rfl hstkle h hsp hspv rfl
  refine ⟨hd, ⟨s.setPc t, .exec hf hin1 hex hspok (Perm.Havoc.refl _ _ _)⟩, fun s' hst' => ?_⟩
  obtain ⟨s1', hx1, -, hh⟩ := Step.inv hf hst'
  rw [hex] at hx1; cases hx1
  -- the callee is entered from `s'`: the jump's result, but for the bytes of the peripheral window
  have hr' : ∀ r, s'.reg r = s.reg r := fun r => by simp only [State.reg, hh.regs, State.setPc]
  have hpc' : s'.pc = t := hh.pc
  have hmem' : ∀ x, ¬ ioMem x → ¬ ((Sig.spec f.sig T).perm (ιp, F) s0).shMem x → s'.mem x = s.mem x :=
    fun x hx hxs => hh.mem_of_sp rfl x hx hxs
  -- the callee's entry: this function's ra, and sp at the entry sp
  have hs := (structOk_spec hst).1
  obtain ⟨hθ1, hθ2⟩ := Fn.callInst_spec hs hpf hI
  let ιc : Val := IExpr.upd ι θ
  have hinreg : Sig.RegsHave ιc s' g.inRegs := by
    intro p hp
    have hpp := hinr p hp
    cases hr : S.reg p.1 with
    | none => rw [hr] at hpp; cases hpp
    | some e =>
      rw [hr] at hpp
      have hv := (h.reg hr).congr' (ι' := ι) (e' := p.2.subst θ) (h.entEq hpp)
      rw [hr']
      unfold HasInt at hv ⊢
      rw [IExpr.eval_subst] at hv
      exact hv
  have hprec : g.pre.holds ιc := by
    have := h.ent hgpre
    unfold Constr.holds at this ⊢
    rw [Typed.Constr.eval_subst] at this
    exact this
  have hn : g.stack ≤ (s'.reg Reg.sp).toNat := by
    rw [hr', hsp0]; omega
  have hentry : Entry Dg t s' :=
    ⟨hpc', by rw [hr', hra]; exact fun hm => he.ret (hsub _ hm),
      by rw [hr', hra]; exact he.retAligned, by rw [hr', hsp0]; exact he.sp⟩
  -- the callee's permission nests in this function's, its precondition holds, and it reads no byte
  -- this function's shared regions add (`VerifiedImg.call_widen`)
  have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
    rw [h.prot y (param_protected hy)]; exact entryVal_param (structOk_spec hst).2.2.1 ιp s0 hy
  have C := h.lendCtx (e := (s'.reg Reg.sp).toNat) hs hok hcov hι (callerPerm_of_pre hs hpre)
    (fun h => absurd h Bool.false_ne_true)
  have hpar0 : ∀ y ∈ f.sig.params, f.entryVal ιp s0 y = ι y :=
    fun y hy => (h.prot y (param_protected hy)).symm
  -- (unit U22b) the fields of what the callee is lent hold, being this function's
  have hfm1 : ∀ y, f.FieldByte (f.entryVal ιp s0) y → s'.mem y = s.mem y :=
    fun y hy => hmem' y (hfc y hy).2.1 (hfc y hy).2.2
  obtain ⟨hN, hgpre, hX, -⟩ := C.enter
    (T := T) (F := F) rfl rfl hpre.2.2.2.2.2.2.2 (fun x hx => (stk_clear hpre x hx).2) (sh_clear_io hpre)
    (nest_call (sf := f.sig.stack) (gs := g.stack) rfl hstkle (by rw [hr', hsp0]; omega)
      (by rw [hr', hsp0]; exact Nat.le_refl _)) hinreg hprec hn
    (fun b hb x hk => C.callee_fields h hfm1 (fun p hp => absurd hp (by
      rw [← slots_nil h hsp hspv hsp0]; exact List.not_mem_nil)) hb hk)
  refine hrun (ιc, F) s' _ hentry hgpre hn hN hX (fun s2 ⟨u, hagu, hds, hm⟩ => hR.ofReach (.done ?_))
  -- (unit U20c) the callee reaches one of its stops: one of this function's, outside `D`
  rcases hds with hdone | hds
  case inr =>
    have hpc2 : s2.pc ∈ Sg := hagu.pc ▸ hds
    exact ⟨(hSg _ hpc2).2, .inr (hSg _ hpc2).1⟩
  obtain ⟨hpc2, hpres, ιg', F', hag, hregs, hpost, -⟩ := hdone
  have hr2 : ∀ r, s2.reg r = u.reg r := fun r => (hagu.reg r).symm
  replace hpres : ∀ r ∈ preservedRegs, s2.reg r = s'.reg r := fun r hr => (hr2 r).trans (hpres r hr)
  replace hregs : Sig.RegsHave ιg' s2 g.outRegs := fun p hp => by rw [hr2]; exact hregs p hp
  replace hpc2 : s2.pc = s'.reg Reg.ra := hagu.pc.symm.trans hpc2
  have hpc2' : s2.pc = s0.reg Reg.ra := by rw [hpc2, hr', hra]
  -- the type after the callee returns, without the slots, describes `s2`
  have h0 : Holds f (f.entryVal ιp s0) { S with slots := [] } s ι :=
    h.slots_sub rfl rfl rfl rfl (fun p hp => absurd hp List.not_mem_nil)
  -- Only a tail call that retains the entry fields must preserve their bytes.
  have hfl2 : (S.fieldsDropped || f.callDrops S θ g) = false → f.FieldsHold (f.entryVal ιp s0) s2.mem := by
    intro hkeep
    simp only [Bool.or_eq_false_iff] at hkeep
    have hkf := C.fields_kept hkeep.2 hpar0 hN rfl hfc
    refine (h.fields hkeep.1).frame fun y hy => ?_
    have hxs := (hfc y hy).2.2
    rw [← hagu.mem y (fun hn => hxs hn.1), ← hmem' y (hfc y hy).2.1 hxs]
    exact hm y (hkf y hy)
  obtain ⟨hθ1', hθ2'⟩ := Fn.callInst_spec hs hpf ((congrArg (f.callInst · g) (slots_nil h hsp hspv hsp0)).trans hI)
  have hH := afterCall_holds (forget := f.callDrops S θ g) hpf hgv h0 hok hθ1' hθ2' hag hregs hpost
    (fun r hr => by rw [hpres r hr, hr'])
    (fun p hp => absurd hp List.not_mem_nil) hfl2
  refine ⟨by unfold InD; rw [hpc2']; exact he.ret, .inl ⟨hpc2', fun r hr => ?_,
    exit_sound hst hpre hH hexit⟩⟩
  rw [hpres r hr, hr']
  exact hk0 r (List.mem_cons_of_mem _ hr)

end NoCompiler.RV32
