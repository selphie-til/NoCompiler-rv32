import NoCompiler.RV32.Sound.Ret
import NoCompiler.RV32.Sound.Call

/-
Tail calls (unit U12, docs/rv32/u12-tail.md): what `Fn.tailOk` gives the proof. The jump (`jal x0`
or `jalr x0`) links nothing, so the callee is entered with this function's entry ra; `keptOk` puts
sp, gp, tp and s0 to s11 back at their entry values too. The callee returns to this function's
caller with the callee-saved registers as they were at the jump, so as at this function's entry, and
with its exit conditions, from which `exitOk` derives this function's: the callee's return is this
function's (`Spec.Done`). (Unit U15b) The callee's global variables are covered as at a call
(`Fn.coverOk`, `nest_glob`).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val Subst STy)

/-- `callInst` reads the registers' types only. -/
theorem instOf_slots {S : Ty} {g : Typed.Sig} {l : List (Int × IExpr)} :
    ∀ ys, instOf { S with slots := l } g ys = instOf S g ys
  | [] => rfl
  | y :: ys => by
    unfold instOf
    rw [show callInst0 { S with slots := l } g y = callInst0 S g y from rfl, instOf_slots ys]

/-- The instructions `tailOk` accepts: `jal x0` and `jalr x0`. -/
theorem tail_shape {f : Fn} {k : Nat} {S : Ty} {i : Instr} (h : f.tailOk k S i = true) :
    (∃ off, i = .jal 0 off) ∨ ∃ rs1 off, i = .jalr 0 rs1 off := by
  unfold Fn.tailOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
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
    the callee reaches one of its stops is a way this function reaches one of its own, outside `D`. -/
theorem tail_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp} {S : Ty}
    {s s0 : State} {ι : Val} {k : Nat} {d : Decoded}
    (hst : f.structOk = true) (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hsp : ∀ x, f.spVar = some x → ι x = (s0.reg Reg.sp).toNat)
    (hspv : ∃ x, f.spVar = some x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (hgv : ∀ p ∈ f.globFacts, ∀ y ∈ p.vars, y ∈ f.protectedVars)
    (h : Holds f (f.entryVal ιp s0) S s ι) (hpc : s.pc = f.pcOf k) (hf : c.fetch s.pc = some d)
    (hd : InD D s)
    (hcalls : ∀ t g Dg, f.callees.lookup t = some (g, Dg) →
      (∃ Sg, MeetsStop c Dg t T g Sg ∧ ∀ x ∈ Sg, x ∈ f.stops ∧ ¬ D.mem x) ∧ Dg.sub D)
    (htl : f.tailOk k S d.instr = true) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D
      (fun s2 => ¬ InD D s2 ∧ (Sig.spec f.sig T).DoneOrStop f.stops (ιp, F) s0 s2) s := by
  have hshape := tail_shape htl
  have hstkle : f.sig.stack ≤ (s0.reg Reg.sp).toNat := hpre.2.2.2.2.2.1
  unfold Fn.tailOk at htl
  rw [Bool.and_eq_true] at htl
  obtain ⟨-, htl⟩ := htl
  rcases hT : f.callTarget k S d.instr with _ | t
  · rw [hT] at htl; cases htl
  rw [hT] at htl
  dsimp only at htl
  rcases hL : f.callees.lookup t with _ | ⟨g, Dg⟩
  · rw [hL] at htl; cases htl
  rw [hL] at htl
  dsimp only at htl
  rcases hI : callInst S g with _ | θ
  · rw [hI] at htl; cases htl
  rw [hI] at htl
  dsimp only at htl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsig, hcov⟩, ht⟩, hgs⟩, hinr⟩, hgpre⟩, hkept⟩, hexit⟩, hfless⟩ := htl
  have hok := calleeSigOk_spec hsig
  obtain ⟨⟨Sg, hmeets, hSg⟩, hsub⟩ := hcalls t g Dg hL
  have hk0 := kept_eq hst h hkept
  have hra : s.reg Reg.ra = s0.reg Reg.ra := hk0 _ (List.mem_cons_self ..)
  have hsp0 : s.reg Reg.sp = s0.reg Reg.sp := hk0 _ (by decide)
  have hex := tail_exec (len := d.len) h hpc hshape hT ht
  have hin1 : InstrOk ((Sig.spec f.sig T).perm (ιp, F) s0) d.instr s := by
    rcases hshape with ⟨off, hi⟩ | ⟨rs1, off, hi⟩ <;> rw [hi] <;> trivial
  have hspok : ((Sig.spec f.sig T).perm (ιp, F) s0).spOk ((s.setPc t).reg Reg.sp) :=
    spOk_same rfl hstkle h hsp hspv rfl
  refine .step hd ⟨s.setPc t, .exec hf hin1 hex hspok (Perm.Havoc.refl _ _ _)⟩ (fun s' hst' => ?_)
  obtain ⟨s1', hx1, -, hh⟩ := Step.inv hf hst'
  rw [hex] at hx1; cases hx1
  -- the callee is entered from `s'`: the jump's result, but for the bytes of the peripheral window
  have hr' : ∀ r, s'.reg r = s.reg r := fun r => by simp only [State.reg, hh.regs, State.setPc]
  have hpc' : s'.pc = t := hh.pc
  -- the callee's entry: this function's ra, and sp at the entry sp
  obtain ⟨hθ1, hθ2⟩ := callInst_spec hI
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
  have hN : ((Sig.spec g T).perm (ιc, F) s').Nest ((Sig.spec f.sig T).perm (ιp, F) s0) :=
    nest_glob hok hcov (perm_globs (structOk_spec hst).1 T ιp F s0)
      (nest_call (sf := f.sig.stack) (gs := g.stack) rfl hstkle (by rw [hr', hsp0]; omega)
        (by rw [hr', hsp0]; exact Nat.le_refl _))
  have hgio : ∀ x, (Spec.stackRegion s' g.stack).mem x → ¬ ioMem x :=
    callee_io hN rfl hpre.2.2.2.2.2.2.2
  -- the callee's shared bytes (its global variables) are this function's, so off its stack region,
  -- which holds the callee's, and off the window
  have hgsh : ∀ x, ((Sig.spec g T).perm (ιc, F) s').shMem x →
      ¬ (Spec.stackRegion s' g.stack).mem x ∧ ¬ ioMem x := fun x hx =>
    ⟨fun hm => (stk_clear hpre x (hN.stk_mem hm)).2 (hN.sh x hx), sh_clear_io hpre x (hN.sh x hx)⟩
  -- this function's shared regions may change while the callee runs (`VerifiedImg.call_widen`): the
  -- callee reads no byte of them it does not share, since its ranges are shared bytes (its global
  -- variables) and its stack region is in this function's
  refine VerifiedImgStop.call_widen hmeets (ιc, F) hentry (callee_pre hok hinreg hprec hn hgio hgsh)
    hn hsub hN (fun x hx => ⟨fun hr => hx.2 (callee_range_sh hok hr),
      fun hm => (stk_clear hpre x (hN.stk_mem hm)).2 hx.1, sh_clear_io hpre x hx.1⟩)
    (fun s2 ⟨u, hagu, hds, _⟩ => .done ?_)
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
    h.slots_sub rfl rfl (fun p hp => absurd hp List.not_mem_nil)
  have hH := afterCall_holds hpf hgv h0 hok ((instOf_slots g.params).trans hI) hag hregs hpost
    (fun r hr => by rw [hpres r hr, hr'])
    (fun p hp => absurd hp List.not_mem_nil) (fieldsHold_of_fieldless hfless)
  refine ⟨by unfold InD; rw [hpc2']; exact he.ret, .inl ⟨hpc2', fun r hr => ?_,
    exit_sound hst hpre hH hexit⟩⟩
  rw [hpres r hr, hr']
  exact hk0 r (List.mem_cons_of_mem _ hr)

end NoCompiler.RV32
