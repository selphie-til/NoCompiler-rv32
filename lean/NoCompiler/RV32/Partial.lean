import NoCompiler.RV32.Sound.Nest

/-
Results without termination (unit U23a, docs/rv32/u23-may-loop-design.md): the lemmas on `ExecP`,
`VerifiedImgP` (RV32/Spec.lean) and `MeetsP` (RV32/Sem.lean), stated on `Core.ReachP` (Core/Reach.lean)
over `Step` (the abbreviation `ReachP` below).

* A result that terminates is one that need not (`VerifiedImgStop.toP`, `VerifiedImg.toP`,
  `MeetsStop.toP`, `Meets.toP`): `Core.ReachP.of_reach`. More stops make a weaker result
  (`VerifiedImgP.mono`, `MeetsP.mono`).
* The memory frame (`VerifiedImgP.frame`): every prefix of every run leaves the bytes the permission
  does not let it write as they were, where it stops.
* On the machine (`VerifiedImgP.hw`, `hwio`, `hwenv`): the first two conjuncts of `VerifiedImgStop.hw`,
  `hwio`, `hwenv` (RV32/Stop.lean). Every finite machine execution that has not left `D` can step, and
  every step it can take is one the permission allows; one that has left `D` is in `Spec.DoneOrStop`.
  There is no third conjunct: a machine execution may stay in `D` for ever. Each conjunct is about a
  finite execution (`HwRun`, `HwIoRun`, `HwEnvRun`) and says nothing about what follows its last state.
* Calls (`ReachP.bindNest`, `ReachP.bindNestAt`, `ReachP.widen`, `VerifiedImgP.call_widen`,
  `VerifiedImgP.call_widenAt`): the call rules of RV32/Call.lean, RV32/Stop.lean and RV32/Sound/Nest.lean
  for every prefix. A callee that terminates gives its `VerifiedImgP` by `toP`.
* (Unit U23c) The checker's call and tail call rules are proved once for a caller's run that ends
  (`Reach`) and for one that need not (every prefix, `ReachP`): `Runs` says how a run is stated,
  `CalleeRuns` what a call needs of its callee. A callee that terminates gives it for `Reach`
  (`VerifiedImgStop.callRuns`), one that need not for every prefix (`VerifiedImgP.callRuns`).

Not part of the trusted base: the definitions a reader checks are in RV32/Spec.lean and RV32/Sem.lean;
everything here is proved from them.
-/
namespace NoCompiler.RV32

/-- Every prefix of `n` steps from a state stays inside `D`, never stuck there, and stops only where
    `Q` holds: `Core.ReachP` over `Step`. `ExecP c P D Q s` is `∀ n, ReachP c P D (¬ InD D ∧ Q) n s`. -/
abbrev ReachP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : Nat → State → Prop :=
  Core.ReachP (Step c P) (InD D) Q

/-! ## Results that terminate, more stops -/

/-- A function that returns or stops is one that returns or stops, or runs for ever. -/
theorem VerifiedImgStop.toP {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (h : VerifiedImgStop c D entry sp stops) : VerifiedImgP c D entry sp stops :=
  fun a s he hpre => Core.ReachP.of_reach (h a s he hpre)

/-- A function that always returns is one that returns or stops, or runs for ever, for any stops. -/
theorem VerifiedImg.toP {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : VerifiedImg c D entry sp) (stops : List Word) : VerifiedImgP c D entry sp stops :=
  (h.toStop stops).toP

/-- More stops: a result with stops `S` is one with any stops `S'` that include them. -/
theorem VerifiedImgP.mono {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {S S' : List Word} (hS : S ⊆ S') (h : VerifiedImgP c D entry sp S) :
    VerifiedImgP c D entry sp S' :=
  fun a s he hpre n => Core.ReachP.mono (fun _ ⟨hf, hd⟩ => ⟨hf, hd.mono hS⟩) (h a s he hpre n)

theorem MeetsStop.toP {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    {stops : List Word} (h : MeetsStop c D entry T σ stops) : MeetsP c D entry T σ stops :=
  VerifiedImgStop.toP h

theorem Meets.toP {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : Meets c D entry T σ) (stops : List Word) : MeetsP c D entry T σ stops :=
  VerifiedImg.toP h stops

theorem MeetsP.mono {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    {S S' : List Word} (hS : S ⊆ S') (h : MeetsP c D entry T σ S) : MeetsP c D entry T σ S' :=
  VerifiedImgP.mono hS h

/-! ## The memory frame -/

/-- Carry an invariant of every step into the goal, for a prefix. -/
theorem ReachP.inv {c : Code} {P : Perm} {D : Dom} {Q I : State → Prop}
    (hI : ∀ u u', I u → Step c P u u' → I u') {n : Nat} {s : State} (h : ReachP c P D Q n s)
    (hs : I s) : ReachP c P D (fun u => Q u ∧ I u) n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact .done ⟨hq, hs⟩
  | step hd hex _ ih => exact .step hd hex (fun s' h' => ih s' h' (hI _ _ hs h'))

/-- Memory outside the writable regions of `P` is unchanged where a prefix stops. -/
theorem ReachP.frame {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {n : Nat} {s : State}
    (h : ReachP c P D Q n s) :
    ReachP c P D (fun u => Q u ∧ ∀ x, ¬ P.writable x → u.mem x = s.mem x) n s :=
  ReachP.inv (I := fun u => ∀ x, ¬ P.writable x → u.mem x = s.mem x)
    (fun _ _ hu hs x hx => (hs.frame x hx).trans (hu x hx)) h (fun _ _ => rfl)

/-- The frame property of a function that need not terminate: where a prefix of a run leaves `D`, it
    has returned as `Done` says or reached a stop, and every byte the permission does not let it write
    is as it was at the entry. -/
theorem VerifiedImgP.frame {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (h : VerifiedImgP c D entry sp stops) (a : α) (s : State)
    (he : Entry D entry s) (hpre : sp.pre a s) (n : Nat) :
    ReachP c (sp.perm a s) D
      (fun s' => (¬ InD D s' ∧ sp.DoneOrStop stops a s s') ∧
        ∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) n s :=
  ReachP.frame (h a s he hpre n)

/-! ## On the machine -/

section
variable {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}

/-- Every state a machine execution reaches inside `D` still satisfies `ExecP`. -/
theorem ExecP.hw_run {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) : ExecP c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | @step s s₁ t hd hs _ ih =>
    have advance (n : Nat) :
        Step c P s s₁ ∧ ReachP c P D (fun v => ¬ InD D v ∧ Q v) n s₁ := by
      cases h (n + 1) with
      | done hq => exact absurd hd hq.1
      | step _ hex hall =>
        obtain ⟨u, hu⟩ := hex
        have ht := hs.toStep hl hu
        exact ⟨ht, hall _ ht⟩
    exact ih (fun n => (advance n).2) ((advance 0).1.loaded hp hl)

/-- No fault and memory safety: inside `D`, the machine can always step, and every step it can take
    is one `P` allows. -/
theorem ExecP.hw_safe {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwRun D s t) (hd : D.mem t.pc) :
    (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := ExecP.hw_run h hl hp hr
  cases ht 1 with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂⟩, fun t' h' => h'.toStep hlt h₁⟩

/-- Leaving `D` (returning or stopping), the postcondition holds. -/
theorem ExecP.hw_final {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) (hf : ¬ D.mem t.pc) : Q t := by
  cases (ExecP.hw_run h hl hp hr).1 1 with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Every state a machine execution with peripherals reaches inside `D` still satisfies `ExecP`. -/
theorem ExecP.hwio_run {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwIoRun D s t) : ExecP c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | @step s s₁ t hd hs _ ih =>
    have advance (n : Nat) :
        Step c P s s₁ ∧ ReachP c P D (fun v => ¬ InD D v ∧ Q v) n s₁ := by
      cases h (n + 1) with
      | done hq => exact absurd hd hq.1
      | step _ hex hall =>
        obtain ⟨u, hu⟩ := hex
        have ht := hs.toStep hl hu
        exact ⟨ht, hall _ ht⟩
    exact ih (fun n => (advance n).2) ((advance 0).1.loaded hp hl)

/-- No fault and memory safety with peripherals: inside `D`, the machine can always step, and every
    step it can take, whatever the peripherals then do to the window, is one `P` allows. -/
theorem ExecP.hwio_safe {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwIoRun D s t) (hd : D.mem t.pc) :
    (∃ t', HwIoStep t t') ∧ ∀ t', HwIoStep t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := ExecP.hwio_run h hl hp hr
  cases ht 1 with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂.toIo⟩, fun t' h' => h'.toStep hlt h₁⟩

/-- Leaving `D` (returning or stopping) with peripherals, the postcondition holds. -/
theorem ExecP.hwio_final {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwIoRun D s t) (hf : ¬ D.mem t.pc) : Q t := by
  cases (ExecP.hwio_run h hl hp hr).1 1 with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Every state a machine execution with peripherals and other agents reaches inside `D` still
    satisfies `ExecP`. -/
theorem ExecP.hwenv_run {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwEnvRun P.sh D s t) : ExecP c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | @step s s₁ t hd hs _ ih =>
    have advance (n : Nat) :
        Step c P s s₁ ∧ ReachP c P D (fun v => ¬ InD D v ∧ Q v) n s₁ := by
      cases h (n + 1) with
      | done hq => exact absurd hd hq.1
      | step _ hex hall =>
        obtain ⟨u, hu⟩ := hex
        have ht := hs.toStep (fun _ h => h) hl hu
        exact ⟨ht, hall _ ht⟩
    exact ih (fun n => (advance n).2) ((advance 0).1.loaded hp hl)

/-- No fault and memory safety with peripherals and other agents: inside `D`, the machine can always
    step, and every step it can take, whatever the peripherals and the agents then write to the window
    and the shared regions, is one `P` allows. -/
theorem ExecP.hwenv_safe {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwEnvRun P.sh D s t) (hd : D.mem t.pc) :
    (∃ t', HwEnvStep P.sh t t') ∧ ∀ t', HwEnvStep P.sh t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := ExecP.hwenv_run h hl hp hr
  cases ht 1 with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂.toEnv⟩, fun t' h' => h'.toStep (fun _ h => h) hlt h₁⟩

/-- Leaving `D` (returning or stopping) with peripherals and other agents, the postcondition holds. -/
theorem ExecP.hwenv_final {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwEnvRun P.sh D s t) (hf : ¬ D.mem t.pc) : Q t := by
  cases (ExecP.hwenv_run h hl hp hr).1 1 with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

end

/-- A function that need not terminate, on the machine: entered as `Entry` says, with the
    precondition, the code loaded and not writable under its permission, and an image whose segments
    are 2-byte aligned, every finite machine execution of it can step while in `D` and steps as the
    permission allows, and is in `Done` or at a stop when it has left `D`. Unlike `VerifiedImgStop.hw`,
    nothing says that it leaves `D`. -/
theorem VerifiedImgP.hw {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgP c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwRun D s t → D.mem t.pc →
      (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwRun D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => ExecP.hw_safe h hl hp hb hr hd, fun _ hr hf => ExecP.hw_final h hl hp hr hf⟩

/-- A function that need not terminate, on the machine with its peripherals: as `VerifiedImgP.hw`,
    for the executions in which the peripheral window may change after every step (`HwIoStep`). -/
theorem VerifiedImgP.hwio {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgP c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwIoRun D s t → D.mem t.pc →
      (∃ t', HwIoStep t t') ∧ ∀ t', HwIoStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwIoRun D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => ExecP.hwio_safe h hl hp hb hr hd, fun _ hr hf => ExecP.hwio_final h hl hp hr hf⟩

/-- A function that need not terminate, on the machine with its peripherals and the agents that
    write its shared regions: as `VerifiedImgP.hwio`, for the executions in which the window and the
    shared regions of the permission may change after every step (`HwEnvStep`). -/
theorem VerifiedImgP.hwenv {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgP c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwEnvRun (sp.shared a s) D s t → D.mem t.pc →
      (∃ t', HwEnvStep (sp.shared a s) t t') ∧
        ∀ t', HwEnvStep (sp.shared a s) t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwEnvRun (sp.shared a s) D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => ExecP.hwenv_safe h hl hp hb hr hd,
    fun _ hr hf => ExecP.hwenv_final h hl hp hr hf⟩

/-! ## Calls -/

/-- **Sequential composition across a call, for a prefix**: `Reach.bind` (RV32/Call.lean) for
    `ReachP`. From every way the callee's prefix stops, `k` finishes the rest of the prefix. -/
theorem ReachP.bindNest {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {n : Nat}
    {s : State} (h : ReachP c Pg Dg Q₁ n s) (hN : Pg.Nest P) (hsh : ∀ x, P.shMem x → Pg.shMem x)
    (hD : Dg.sub D) (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ m ≤ n, ∀ s', Q₁ s' → ReachP c P D Q₂ m s') : ReachP c P D Q₂ n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact k _ (Nat.le_refl _) _ hq
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    refine .step (hD _ hd) ⟨s₁, h₁.nest_up hN⟩ (fun s' h' => ?_)
    have h'' := Step.nest_down hN hsh hsp h₁ h'
    obtain ⟨d, hf⟩ : ∃ d, c.fetch _ = some d := by
      cases h₁ with
      | exec hf => exact ⟨_, hf⟩
    obtain ⟨s₂, -, hspok, hh⟩ := Step.inv hf h''
    exact ih s' h'' (by simp only [State.reg, hh.regs]; exact hspok)
      (fun m hm => k m (Nat.le_succ_of_le hm))

/-- **Sequential composition across a call that lends stack bytes, for a prefix**: `Reach.bindAt`
    (RV32/Sound/Nest.lean) for `ReachP`. -/
theorem ReachP.bindNestAt {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {n : Nat}
    {s : State} (h : ReachP c Pg Dg Q₁ n s) (hN : Pg.NestAt P) (hsh : ∀ x, P.shMem x → Pg.shMem x)
    (hD : Dg.sub D) (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ m ≤ n, ∀ s', Q₁ s' → ReachP c P D Q₂ m s') : ReachP c P D Q₂ n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact k _ (Nat.le_refl _) _ hq
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    refine .step (hD _ hd) ⟨s₁, h₁.nestAt_up hN hsp⟩ (fun s' h' => ?_)
    have h'' := Step.nestAt_down hN hsh hsp h₁ h'
    obtain ⟨d, hf⟩ : ∃ d, c.fetch _ = some d := by
      cases h₁ with
      | exec hf => exact ⟨_, hf⟩
    obtain ⟨s₂, -, hspok, hh⟩ := Step.inv hf h''
    exact ih s' h'' (by simp only [State.reg, hh.regs]; exact hspok)
      (fun m hm => k m (Nat.le_succ_of_le hm))

/-- **Widening the havoc of a prefix**: `Reach.widen` (RV32/Call.lean) for `ReachP`. A prefix under
    `P` gives a prefix of the same length under `P` with the regions `hs` added to its shared bytes,
    when `P` does not let the run read the bytes this newly frees; where the widened prefix stops it
    agrees, but for those bytes, with a state where the first one stops. -/
theorem ReachP.widen {c : Code} {P : Perm} {hs : List Region} {D : Dom} {Q : State → Prop}
    (hX : ∀ x, P.New hs x → (¬ ∃ r ∈ P.rd ++ P.wr, r.mem x) ∧ ¬ P.stk.mem x ∧ ¬ ioMem x)
    {n : Nat} {s : State} (h : ReachP c P D Q n s) :
    ∀ s', P.Agree hs s s' →
      ReachP c (P.widen hs) D (fun t => ∃ u, P.Agree hs u t ∧ Q u) n s' := by
  classical
  induction h with
  | zero => exact fun _ _ => .zero
  | done hq => exact fun s' ha => .done ⟨_, ha, hq⟩
  | @step n s hd hex _ ih =>
    intro s' ha
    have hd' : InD D s' := by unfold InD at *; rw [← ha.pc]; exact hd
    refine .step hd' ?_ (fun t' ht' => ?_)
    · obtain ⟨s₁, h₁⟩ := hex
      cases h₁ with
      | exec hf hok hx hsp _ =>
        obtain ⟨v', hx', hag'⟩ := exec_agree hX ha hok hx
        exact ⟨v', .exec (by rw [← ha.pc]; exact hf) (instrOk_of_regs ha.regs hok) hx'
          (by rw [← hag'.reg]; exact hsp) (Perm.Havoc.refl _ _ _)⟩
    · cases ht' with
      | exec hf' hok' hx' hsp' hh' =>
        rename_i v₁' d
        have hok0 : InstrOk P d.instr s' := hok'
        obtain ⟨v₁, hx1, hag1⟩ := exec_agree hX ha.symm hok0 hx'
        -- the first run's havoc: the second's result on the bytes both may havoc, `v₁` elsewhere
        let free : Word → Prop := fun x => P.lost (s.reg Reg.sp) (v₁.reg Reg.sp) x ∨
          P.gained (s.reg Reg.sp) (v₁.reg Reg.sp) x ∨ ioMem x ∨ P.shMem x
        let t : State := ⟨v₁.regs, v₁.pc, fun x => if free x then t'.mem x else v₁.mem x, t'.csr⟩
        have hht : P.Havoc s v₁ t := ⟨rfl, rfl, fun x h1 h2 h3 h4 => by
          show (if free x then t'.mem x else v₁.mem x) = v₁.mem x
          rw [ite_eq_right (by rintro (h | h | h | h) <;> contradiction)]⟩
        have hsps : s'.reg Reg.sp = s.reg Reg.sp := (ha.reg _).symm
        have hspv : v₁'.reg Reg.sp = v₁.reg Reg.sp := hag1.reg _
        have hst : Step c P s t :=
          .exec (by rw [ha.pc]; exact hf') (instrOk_of_regs ha.symm.regs hok0) hx1
            (by rw [← hspv]; exact hsp') hht
        refine ih t hst t' ⟨hag1.regs.symm.trans hh'.regs.symm, hag1.pc.symm.trans hh'.pc.symm,
          fun x hx => ?_, rfl⟩
        show (if free x then t'.mem x else v₁.mem x) = t'.mem x
        by_cases hfr : free x
        · rw [ite_eq_left hfr]
        · rw [ite_eq_right hfr]
          have hsh : ¬ P.shMem x := fun h => hfr (.inr (.inr (.inr h)))
          rw [(hag1.mem x hx).symm]
          refine (hh'.mem x ?_ ?_ (fun h => hfr (.inr (.inr (.inl h)))) ?_).symm
          · rw [hsps, hspv]; exact fun h => hfr (.inl h)
          · rw [hsps, hspv]; exact fun h => hfr (.inr (.inl h))
          · intro hw
            rcases Perm.widen_shMem.1 hw with h | h
            · exact hsh h
            · exact hx ⟨h, hsh⟩

/-- **The call rule of a callee that need not terminate (unit U23a).** As `VerifiedImgStop.call_widen`
    (RV32/Stop.lean), for every prefix of the caller's run and a callee with `VerifiedImgP`: the caller
    continues from every state the callee can end in, which agrees, but for the bytes the caller's
    shared regions add, with a state `u` that `DoneOrStop` describes and in which every byte the
    callee's permission does not let it write is as it was. A callee that terminates gives its
    `VerifiedImgP` by `VerifiedImg.toP` or `VerifiedImgStop.toP`; with no stops this is the prefix form
    of `VerifiedImg.call_widen`. -/
theorem VerifiedImgP.call_widen {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} {P : Perm} {Q : State → Prop} {s : State}
    (hg : VerifiedImgP c Dg entry sp stops) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).Nest P)
    (hX : ∀ x, (sp.perm a s).New P.sh x → (¬ ∃ r ∈ (sp.perm a s).rd ++ (sp.perm a s).wr, r.mem x) ∧
      ¬ (sp.perm a s).stk.mem x ∧ ¬ ioMem x)
    (n : Nat)
    (k : ∀ m ≤ n, ∀ s', (∃ u, (sp.perm a s).Agree P.sh u s' ∧ sp.DoneOrStop stops a s u ∧
      ∀ x, ¬ (sp.perm a s).writable x → u.mem x = s.mem x) → ReachP c P D Q m s') :
    ReachP c P D Q n s := by
  have hw := ReachP.widen hX (hg.frame a s he hpre n) s (Perm.Agree.refl s)
  refine ReachP.bindNest hw ⟨hN.rd, hN.wr, hN.gStk, hN.pStk, hN.lo, hN.hi, fun x hx => ?_⟩
    (fun x hx => Perm.widen_shMem.2 (.inr hx)) hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun m hm s' ⟨u, hag, ⟨_, hd⟩, hmem⟩ => k m hm s' ⟨u, hag, hd, hmem⟩)
  rcases Perm.widen_shMem.1 hx with h | h
  · exact hN.sh x h
  · exact h

/-- **The call rule of a callee that need not terminate, lent stack bytes (unit U23a).**
    `VerifiedImgP.call_widen` with `Perm.NestAt`, as `VerifiedImgStop.call_widenAt`
    (RV32/Sound/Nest.lean). -/
theorem VerifiedImgP.call_widenAt {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} {P : Perm} {Q : State → Prop} {s : State}
    (hg : VerifiedImgP c Dg entry sp stops) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).NestAt P)
    (hX : ∀ x, (sp.perm a s).New P.sh x → (¬ ∃ r ∈ (sp.perm a s).rd ++ (sp.perm a s).wr, r.mem x) ∧
      ¬ (sp.perm a s).stk.mem x ∧ ¬ ioMem x)
    (n : Nat)
    (k : ∀ m ≤ n, ∀ s', (∃ u, (sp.perm a s).Agree P.sh u s' ∧ sp.DoneOrStop stops a s u ∧
      ∀ x, ¬ (sp.perm a s).writable x → u.mem x = s.mem x) → ReachP c P D Q m s') :
    ReachP c P D Q n s := by
  have hw := ReachP.widen hX (hg.frame a s he hpre n) s (Perm.Agree.refl s)
  refine ReachP.bindNestAt hw ⟨hN.rd, hN.wr, hN.gStk, hN.pStk, hN.lo, hN.hi, fun x hx => ?_⟩
    (fun x hx => Perm.widen_shMem.2 (.inr hx)) hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun m hm s' ⟨u, hag, ⟨_, hd⟩, hmem⟩ => k m hm s' ⟨u, hag, hd, hmem⟩)
  rcases Perm.widen_shMem.1 hx with h | h
  · exact hN.sh x h
  · exact h

/-! ## A caller's run across a call (unit U23c) -/

/-- (unit U23c) How the checker's soundness states that a run goes on from a state to where `Q`
    holds: `Reach` (the run ends there, `Runs.reach`) or, for every `n`, `ReachP` (every prefix,
    `Runs.prefixes`). The call and tail call rules (RV32/Sound/Call.lean, RV32/Sound/Tail.lean) are
    proved for any such `R`. -/
structure Runs (c : Code) (P : Perm) (D : Dom) (R : (State → Prop) → State → Prop) : Prop where
  ofReach : ∀ {Q : State → Prop} {s : State}, Reach c P D Q s → R Q s
  mono : ∀ {Q Q' : State → Prop} {s : State}, (∀ s, Q s → Q' s) → R Q s → R Q' s

theorem Runs.reach (c : Code) (P : Perm) (D : Dom) : Runs c P D (Reach c P D) :=
  ⟨id, fun hq h => Core.Reach.mono hq h⟩

theorem Runs.prefixes (c : Code) (P : Perm) (D : Dom) :
    Runs c P D (fun Q s => ∀ n, ReachP c P D Q n s) :=
  ⟨fun h => Core.ReachP.of_reach h, fun hq h n => Core.ReachP.mono hq (h n)⟩

/-- (unit U23c) What a call or a tail call needs of the callee it enters at `entry`, verified on `Dg`
    with the spec `sp` and the stops `stops`, for a caller with the permission `P` whose run is
    stated by `R`: from an entry state with the precondition, whose permission nests in `P` (lent
    stack bytes, `Perm.NestAt`) and adds no byte the callee may read, the caller's run goes on as
    from every state the callee can end in (as `VerifiedImgStop.call_widenAt` gives it). -/
def CalleeRuns {α : Type} (R : (State → Prop) → State → Prop) (P : Perm) (Dg : Dom) (entry : Word)
    (sp : Spec α) (stops : List Word) : Prop :=
  ∀ (a : α) (s : State) (Q : State → Prop), Entry Dg entry s → sp.pre a s →
    sp.stack ≤ (s.reg Reg.sp).toNat → (sp.perm a s).NestAt P →
    (∀ x, (sp.perm a s).New P.sh x → (¬ ∃ r ∈ (sp.perm a s).rd ++ (sp.perm a s).wr, r.mem x) ∧
      ¬ (sp.perm a s).stk.mem x ∧ ¬ ioMem x) →
    (∀ s', (∃ u, (sp.perm a s).Agree P.sh u s' ∧ sp.DoneOrStop stops a s u ∧
      ∀ x, ¬ (sp.perm a s).writable x → u.mem x = s.mem x) → R Q s') → R Q s

/-- (unit U23c) A callee that returns or stops, on a region inside `D`, lets a caller's run end. -/
theorem VerifiedImgStop.callRuns {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} {P : Perm} (hg : VerifiedImgStop c Dg entry sp stops) (hD : Dg.sub D) :
    CalleeRuns (Reach c P D) P Dg entry sp stops :=
  fun a _ _ he hpre hn hN hX k => hg.call_widenAt a he hpre hn hD hN hX k

/-- (unit U23c) A callee that need not terminate, on a region inside `D`, lets every prefix of a
    caller's run go on. -/
theorem VerifiedImgP.callRuns {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} {P : Perm} (hg : VerifiedImgP c Dg entry sp stops) (hD : Dg.sub D) :
    CalleeRuns (fun Q s => ∀ n, ReachP c P D Q n s) P Dg entry sp stops :=
  fun a _ _ he hpre hn hN hX k n =>
    hg.call_widenAt a he hpre hn hD hN hX n (fun m _ s' h => k s' h m)

end NoCompiler.RV32
