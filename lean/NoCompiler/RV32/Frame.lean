import NoCompiler.RV32.Adequacy

/-
The memory frame of a verified RV32 function: the bytes its permission does not let it write are
unchanged when it returns. The counterpart of `Reach.frame` and `VerifiedImg.frame` of
NoCompiler/Lemmas.lean and NoCompiler/Spec.lean (RV64).

`Meets` (RV32/Sem.lean) does not state it, as RV64's `Meets` does not: it is a corollary, from the
one-step frame `Step.frame` (RV32/Adequacy.lean) carried along the run by an invariant. A caller
that has a callee's `Meets` needs it to know what the callee left alone (phase5-widening-design.md,
U7 and U9; the call rule is U9's).

What `P.writable` holds, and so what the frame lets change: the read-write ranges, the stack region,
the peripheral window (unit U14a) and the shared regions, the constant ranges a signature names as
globals, read-only ones included (unit U15a): other agents may write those at any moment.

Not part of the trusted base: the statements are about `Reach` and `Exec` (RV32/Spec.lean), which
a reader checks, and are proved.
-/
namespace NoCompiler.RV32

/-- Carry an invariant of every step into the goal. -/
theorem Reach.inv {c : Code} {P : Perm} {D : Dom} {Q I : State → Prop}
    (hI : ∀ u u', I u → Step c P u u' → I u') {s : State} (h : Reach c P D Q s) (hs : I s) :
    Reach c P D (fun u => Q u ∧ I u) s := by
  induction h with
  | done hq => exact .done ⟨hq, hs⟩
  | step hd hex _ ih => exact .step hd hex (fun s' h' => ih s' h' (hI _ _ hs h'))

/-- Memory outside the writable regions of `P` is unchanged when a run ends. -/
theorem Reach.frame {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Reach c P D Q s) :
    Reach c P D (fun u => Q u ∧ ∀ x, ¬ P.writable x → u.mem x = s.mem x) s :=
  Reach.inv (I := fun u => ∀ x, ¬ P.writable x → u.mem x = s.mem x)
    (fun _ _ hu hs x hx => (hs.frame x hx).trans (hu x hx)) h (fun _ _ => rfl)

/-- The frame property of a verified function: it returns as `Done` says, and every byte its
    permission does not let it write is as it was at the entry. -/
theorem VerifiedImg.frame {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : VerifiedImg c D entry sp) (a : α) (s : State) (he : Entry D entry s) (hpre : sp.pre a s) :
    Exec c (sp.perm a s) D
      (fun s' => sp.Done a s s' ∧ ∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) s :=
  Core.Reach.mono (fun _ ⟨⟨hf, hd⟩, hm⟩ => ⟨hf, hd, hm⟩) (Reach.frame (h a s he hpre))

end NoCompiler.RV32
