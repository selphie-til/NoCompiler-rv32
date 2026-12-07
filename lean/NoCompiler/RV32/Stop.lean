import NoCompiler.RV32.Frame
import NoCompiler.RV32.Sem

/-
Results with stops (unit U20a, docs/rv32/u20-noreturn-design.md): the lemmas on `Spec.DoneOrStop`,
`VerifiedImgStop` (RV32/Spec.lean) and `MeetsStop` (RV32/Sem.lean).

* With no stops a result with stops is the plain one (`VerifiedImgStop.nil_iff`, `MeetsStop.nil_iff`):
  `s'.pc ∈ []` is false.
* More stops make a weaker result (`VerifiedImgStop.mono`, `MeetsStop.mono`), and a plain result is a
  result with any stops (`VerifiedImg.toStop`, `Meets.toStop`). A caller whose stops include its
  callee's uses these to put the callee's result in the caller's form.
* The memory frame (`VerifiedImgStop.frame`) and the machine-level theorems (`VerifiedImgStop.hw`,
  `hwio`, `hwenv`) are those of RV32/Frame.lean and RV32/Adequacy.lean with `DoneOrStop` for `Done`:
  `Reach.frame` and the `Exec.hw*` theorems are stated for any postcondition. Leaving `D`, a machine
  execution is at the entry `ra` with the kept registers and the postcondition, or at a stop; the
  memory frame holds there too.

Not part of the trusted base: the definitions a reader checks are in RV32/Spec.lean and RV32/Sem.lean;
everything here is proved from them.
-/
namespace NoCompiler.RV32

/-! ## No stops, more stops -/

theorem Spec.doneOrStop_nil {α : Type} (sp : Spec α) (a : α) (s s' : State) :
    sp.DoneOrStop [] a s s' ↔ sp.Done a s s' := by
  simp [Spec.DoneOrStop]

theorem Spec.DoneOrStop.mono {α : Type} {sp : Spec α} {S S' : List Word} (hS : S ⊆ S') {a : α}
    {s s' : State} (h : sp.DoneOrStop S a s s') : sp.DoneOrStop S' a s s' :=
  h.imp_right (fun hm => hS hm)

/-- More stops: a result with stops `S` is one with any stops `S'` that include them. -/
theorem VerifiedImgStop.mono {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {S S' : List Word} (hS : S ⊆ S') (h : VerifiedImgStop c D entry sp S) :
    VerifiedImgStop c D entry sp S' :=
  fun a s he hpre => Core.Reach.mono (fun _ ⟨hf, hd⟩ => ⟨hf, hd.mono hS⟩) (h a s he hpre)

/-- A function that always returns is one that returns or stops, for any stops. -/
theorem VerifiedImg.toStop {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : VerifiedImg c D entry sp) (stops : List Word) : VerifiedImgStop c D entry sp stops :=
  fun a s he hpre => Core.Reach.mono (fun _ ⟨hf, hd⟩ => ⟨hf, Or.inl hd⟩) (h a s he hpre)

/-- With no stops, the result with stops is the plain one. -/
theorem VerifiedImgStop.nil_iff {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α} :
    VerifiedImgStop c D entry sp [] ↔ VerifiedImg c D entry sp :=
  ⟨fun h a s he hpre => Core.Reach.mono
      (fun _ ⟨hf, hd⟩ => ⟨hf, (Spec.doneOrStop_nil sp a s _).mp hd⟩) (h a s he hpre),
    fun h => h.toStop []⟩

theorem MeetsStop.mono {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    {S S' : List Word} (hS : S ⊆ S') (h : MeetsStop c D entry T σ S) : MeetsStop c D entry T σ S' :=
  VerifiedImgStop.mono hS h

theorem Meets.toStop {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : Meets c D entry T σ) (stops : List Word) : MeetsStop c D entry T σ stops :=
  VerifiedImg.toStop h stops

/-- With no stops, `MeetsStop` is `Meets`: a module whose function has no stops states `Meets`. -/
theorem MeetsStop.nil_iff {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig} :
    MeetsStop c D entry T σ [] ↔ Meets c D entry T σ :=
  VerifiedImgStop.nil_iff

/-! ## The memory frame -/

/-- The frame property of a function with stops: it returns as `Done` says or reaches a stop, and
    every byte its permission does not let it write is as it was at the entry. -/
theorem VerifiedImgStop.frame {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (h : VerifiedImgStop c D entry sp stops) (a : α) (s : State)
    (he : Entry D entry s) (hpre : sp.pre a s) :
    Exec c (sp.perm a s) D
      (fun s' => sp.DoneOrStop stops a s s' ∧ ∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x)
      s :=
  Core.Reach.mono (fun _ ⟨⟨hf, hd⟩, hm⟩ => ⟨hf, hd, hm⟩) (Reach.frame (h a s he hpre))

/-! ## On the machine -/

/-- A function with stops on the machine: as `VerifiedImg.hw`, ending in `Done` or at a stop when it
    leaves `D`. -/
theorem VerifiedImgStop.hw {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgStop c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwRun D s t → D.mem t.pc →
      (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwRun D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwStep (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hw_safe h hl hp hb hr hd, fun _ hr hf => Exec.hw_final h hl hp hr hf,
    Exec.hw_terminates h hl hp⟩

/-- A function with stops on the machine with its peripherals: as `VerifiedImg.hwio`, ending in
    `Done` or at a stop when it leaves `D`. -/
theorem VerifiedImgStop.hwio {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgStop c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwIoRun D s t → D.mem t.pc →
      (∃ t', HwIoStep t t') ∧ ∀ t', HwIoStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwIoRun D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwIoStep (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hwio_safe h hl hp hb hr hd, fun _ hr hf => Exec.hwio_final h hl hp hr hf,
    Exec.hwio_terminates h hl hp⟩

/-- A function with stops on the machine with its peripherals and the agents that write its shared
    regions: as `VerifiedImg.hwenv`, ending in `Done` or at a stop when it leaves `D`. -/
theorem VerifiedImgStop.hwenv {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    {stops : List Word} (hv : VerifiedImgStop c D entry sp stops) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwEnvRun (sp.shared a s) D s t → D.mem t.pc →
      (∃ t', HwEnvStep (sp.shared a s) t t') ∧
        ∀ t', HwEnvStep (sp.shared a s) t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwEnvRun (sp.shared a s) D s t → ¬ D.mem t.pc → sp.DoneOrStop stops a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwEnvStep (sp.shared a s) (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hwenv_safe h hl hp hb hr hd, fun _ hr hf => Exec.hwenv_final h hl hp hr hf,
    Exec.hwenv_terminates h hl hp⟩

end NoCompiler.RV32
