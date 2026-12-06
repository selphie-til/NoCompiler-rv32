import NoCompiler.RV32.Spec

/-
What an `Exec` proof says about the RV32 machine (`HwStep`), which fetches its instructions
from memory and checks no permission (the counterpart of NoCompiler/Adequacy.lean and
NoCompiler/A64/Adequacy.lean).

Given that memory holds the code image at entry (`Code.Loaded`: every segment of it) and that
nothing `P` lets the program write overlaps the code (`Protected`: no segment, so the image stays
loaded), and that every segment of the image starts at a 2-byte aligned address (`Code.Aligned`),
every machine execution from the starting state that has not yet left the region `D`:

* `Exec.hw_safe`: can take a step (the pc is 2-aligned, the instruction fetched from memory
  decodes, it does not fault), and every step it can take is a step `P` allows: the
  instruction is the one the image says and its loads and stores lie in `P`;
* `Exec.hw_final`: satisfies the postcondition when it leaves `D`;
* `Exec.hw_terminates`: cannot stay in `D` forever;

and `VerifiedImg.hw` states the three for a function specification. The same three hold of the
machine with its peripherals (`HwIoStep`: after every machine step the peripheral window may hold
anything, unit U14a): `Exec.hwio_safe`, `Exec.hwio_final`, `Exec.hwio_terminates` and
`VerifiedImg.hwio`; and of the machine with its peripherals and the other agents that write the
function's global variables (`HwEnvStep sh`: after every machine step the window and the bytes of `sh`
may hold anything, unit U15a): `Exec.hwenv_safe`, `Exec.hwenv_final`, `Exec.hwenv_terminates` and
`VerifiedImg.hwenv`, over the shared regions of the permission. They are proved once, here, for every
program. This file is not part of the trusted base: the definitions a reader checks are `HwStep`,
`HwIoStep`, `HwEnvStep` and `fetchMem`
(RV32/Step.lean), `Code.Loaded` and `Protected` below.

`HwStep` is deterministic and has no interrupts and no peripherals. `Step` also lets the bytes of the
stack region that an instruction moves across the sp, the bytes of the peripheral window and the bytes
of the shared regions (`Perm.shMem`) take any value (`Perm.Havoc`, RV32/Step.lean), and (unit U19a) every
CSR too, since `Perm.Havoc` says nothing of `State.csr`; and it has no result whose sp is above the top of
the stack region (`Perm.spOk`). `HwIoStep` and `HwEnvStep` also leave every CSR free. Where `Step` allows an instruction at all, the machine's result is one of the results
it allows (`HwStep.toStep`: the no-havoc choice), and so is every result of `HwIoStep`
(`HwIoStep.toStep`: the window's bytes are among those the havoc frees) and of `HwEnvStep`
(`HwEnvStep.toStep`), so the theorems above hold of all three; and a `Step` is a machine step but for those bytes (`Step.toHw`). The frame (`Step.frame`) does
not change: the bytes `Step` may havoc are bytes of the stack region, of the window and of the shared
regions, which `P.writable` holds whole.

## What the premises stand for on the ESP32-C61

None of this is checked against the ESP32-C61 Technical Reference Manual; it states what the
hypotheses would have to mean for a real board, and these are assumptions about the loader, the
caller and the hardware.

The theorems assume `Code.Loaded c s.mem` only for the entry state, and `Protected c P` for the
permission of the function. They do not assume that memory is never written by anything else;
that is the environment (docs/isa/trust.md: one thread of control, interrupts that write only
below the current sp, no DMA into memory the function holds). The model's memory is total, so
a hardware access fault (an address nothing is mapped at, or one the hart may not access) is not
a step the theorems rule out: that every address of a capability of the function is ordinary RAM
the hart may access is an assumption on the caller (trust.md, environment).

* Code in flash, run in place (XIP): `Code.Loaded` says that the bytes the hart fetches from the
  base of each segment onwards are the bytes of the ELF image the proof was made about (the right
  image is flashed, the flash is mapped at the segment's base, and nothing rewrites the flash or
  the mapping while the function runs). The model writes a store to such an address into memory like any other;
  what the hardware does with it is not modelled. `Protected` is only a statement about the
  permission: it is a hypothesis that the function's writable regions (its signature's
  capabilities and its stack region) do not cover a code address.
* Code in IRAM: `Code.Loaded` says that the whole segment was in IRAM, equal to the segment, when
  the function was entered (a copy made by the bootloader or a loader). IRAM is writable, so
  here `Protected` is a real restriction: the function's own writable regions and stack do not
  overlap any segment of its code. Code written by other agents (another task, DMA, an interrupt handler that
  writes IRAM) is outside the theorem, as is any instruction cache that does not see a write
  (the model has no cache).

In both cases the model reads the instruction from memory at every step. A function whose bytes
differ from the image at entry, or a segment placed at an address that is not 2-aligned, is not
covered. The image is a list of segments with gaps between them; what lies in a gap is not
claimed to be anything, and `Protected` says nothing about it.
-/
namespace NoCompiler.RV32

/-- Writable memory and code do not overlap: no byte of any segment is writable. `P.writable` is the
    bytes `P` could let a run write for some value of sp, the stack region included, so this does
    not depend on a state. -/
def Protected (c : Code) (P : Perm) : Prop := ∀ x, P.writable x → ¬ c.mem x

/-- Every segment of the image starts at a 2-aligned address, so the pc of an instruction fetched
    from it is 2-aligned. -/
def Code.Aligned (c : Code) : Prop := ∀ g ∈ c.segs, aligned g.base 2

instance (c : Code) : Decidable c.Aligned := inferInstanceAs (Decidable (∀ g ∈ c.segs, _))

/-- A machine execution from `s` to `t` whose every state before `t` is in `D`. -/
inductive HwRun (D : Dom) : State → State → Prop
  | refl {s : State} : HwRun D s s
  | step {s s₁ t : State} : D.mem s.pc → HwStep s s₁ → HwRun D s₁ t → HwRun D s t

/-! ## The memory frame of a step -/

/-- A store changes the bytes it writes and no others. -/
theorem writeLE_frame (m : Word → Byte) (v : Nat) (n : Nat) :
    ∀ (a x : Word), (∀ i, i < n → x ≠ a + BitVec.ofNat 32 i) → writeLE m a v n x = m x := by
  induction n generalizing v with
  | zero => intro a x _; rfl
  | succ n ih =>
    intro a x h
    have h0 : x ≠ a := by simpa using h 0 (by omega)
    have h1 : ∀ i, i < n → x ≠ (a + 1) + BitVec.ofNat 32 i := by
      intro i hi he
      refine h (i + 1) (by omega) ?_
      rw [he, BitVec.ofNat_add]
      bv_omega
    simp only [writeLE, h0, ite_false]
    exact ih (v / 256) (a + 1) x h1

/-- The bytes read depend only on the bytes at the addresses. -/
theorem readLE_congr (m m' : Word → Byte) :
    ∀ (n : Nat) (a : Word), (∀ i, i < n → m (a + BitVec.ofNat 32 i) = m' (a + BitVec.ofNat 32 i)) →
      readLE m a n = readLE m' a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 : m a = m' a := by simpa using h 0 (by omega)
    have ih := readLE_congr m m' n (a + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 32 (i + 1) = a + 1 + BitVec.ofNat 32 i by
        rw [BitVec.ofNat_add]; bv_omega] at this)
    simp only [readLE, h0, ih]

theorem State.setReg_mem (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  unfold State.setReg
  split <;> rfl

theorem jumpTo_mem {s s' : State} {t : Word} (h : jumpTo s t = some s') : s'.mem = s.mem := by
  unfold jumpTo at h
  split at h
  · cases h; rfl
  · cases h

/-- A step writes only bytes `P` lets it write. -/
theorem exec_frame {P : Perm} {i : Instr} {len : Nat} {s s' : State} (hok : InstrOk P i s)
    (h : exec i len s = some s') : ∀ x, ¬ P.writable x → s'.mem x = s.mem x := by
  intro x hx
  have mem_eq : s'.mem = s.mem → s'.mem x = s.mem x := fun e => by rw [e]
  cases i with
  | lui rd imm => cases h; exact mem_eq (State.setReg_mem ..)
  | auipc rd imm => cases h; exact mem_eq (State.setReg_mem ..)
  | jal rd off =>
    simp only [exec] at h
    exact mem_eq ((jumpTo_mem h).trans (State.setReg_mem ..))
  | jalr rd rs1 off =>
    simp only [exec] at h
    exact mem_eq ((jumpTo_mem h).trans (State.setReg_mem ..))
  | branch op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · exact mem_eq (jumpTo_mem h)
    · cases h; rfl
  | load op rd rs1 off =>
    simp only [exec] at h
    split at h
    · cases h; exact mem_eq (State.setReg_mem ..)
    · cases h
  | store op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · cases h
      refine writeLE_frame _ _ _ _ _ (fun i hi he => hx ?_)
      rw [he]
      rcases hok with hok | ⟨hw, hok⟩
      · exact Perm.writable_of_at (hok i hi)
      · exact Or.inr (Or.inr (Or.inl (hok i (hw ▸ hi)).1))
    · cases h
  | iop op rd rs1 imm => cases h; exact mem_eq (State.setReg_mem ..)
  | shift op rd rs1 sh => cases h; exact mem_eq (State.setReg_mem ..)
  | rop op rd rs1 rs2 => cases h; exact mem_eq (State.setReg_mem ..)
  | csr op rd src c =>
    simp only [exec] at h
    cases h
    refine mem_eq ((State.setReg_mem ..).trans ?_)
    split <;> rfl

/-- A step changes only bytes `P` lets it write. The bytes it may havoc (`Perm.lost`, `Perm.gained`,
    `ioMem`, `Perm.shMem`) are bytes of the stack region, of the peripheral window and of the shared
    regions, which `P.writable` holds whole, so the frame does not depend on the havoc. -/
theorem Step.frame {c : Code} {P : Perm} {s s' : State} (h : Step c P s s') :
    ∀ x, ¬ P.writable x → s'.mem x = s.mem x := by
  cases h with
  | exec _ hok hx _ hh =>
    intro x hw
    rw [hh.mem x (fun hl => hw (Or.inr (Or.inl hl.1.1))) (fun hg => hw (Or.inr (Or.inl hg.2.1)))
      (fun hi => hw (Or.inr (Or.inr (Or.inl hi)))) (fun hs => hw (Or.inr (Or.inr (Or.inr hs))))]
    exact exec_frame hok hx x hw

/-! ## The image stays loaded -/

/-- Loading a segment depends only on its bytes. -/
theorem Seg.loaded_preserved {g : Seg} {m m' : Word → Byte} (hl : g.Loaded m)
    (h : ∀ x, g.mem x → m' x = m x) : g.Loaded m' := by
  intro i hi
  rw [← hl i hi]
  have hb : ∀ k : Nat, k < 2 → g.mem (g.base + BitVec.ofNat 32 (2 * i) + BitVec.ofNat 32 k) := by
    intro k hk
    unfold Seg.mem
    have e : g.base + BitVec.ofNat 32 (2 * i) + BitVec.ofNat 32 k - g.base =
        BitVec.ofNat 32 (2 * i) + BitVec.ofNat 32 k := by bv_omega
    rw [e, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have h0 := h _ (by simpa using hb 0 (by omega))
  have h1 := h (g.base + BitVec.ofNat 32 (2 * i) + 1) (hb 1 (by omega))
  unfold read16
  simp only [readLE, h0, h1]

/-- Loading depends only on the bytes of the image. -/
theorem Code.loaded_preserved {c : Code} {m m' : Word → Byte} (hl : c.Loaded m)
    (h : ∀ x, c.mem x → m' x = m x) : c.Loaded m' :=
  fun g hg => Seg.loaded_preserved (hl g hg) fun x hx => h x ⟨g, hg, hx⟩

theorem Step.loaded {c : Code} {P : Perm} {s s' : State} (h : Step c P s s')
    (hp : Protected c P) (hl : c.Loaded s.mem) : c.Loaded s'.mem :=
  Code.loaded_preserved hl fun x hx => h.frame x (fun hw => hp x hw hx)

/-! ## The machine and `Step` -/

/-- A machine step from a state where `P` allows a step is a `P`-step: the machine's result is the
    no-havoc choice of `Step`. -/
theorem HwStep.toStep {c : Code} {P : Perm} {s s₁ s' : State} (hl : c.Loaded s.mem)
    (hP : Step c P s s₁) (h : HwStep s s') : Step c P s s' := by
  cases hP with
  | exec hf hok hx1 hsp1 _ =>
    cases h with
    | exec _ hd hxs =>
      rw [Code.fetchMem_eq hl hf] at hd
      cases hd
      rw [hxs] at hx1
      cases hx1
      exact .exec hf hok hxs hsp1 (Perm.Havoc.refl P s _)

/-- A machine step with its peripherals from a state where `P` allows a step is a `P`-step: the
    window bytes it changes are among those `Perm.Havoc` frees. -/
theorem HwIoStep.toStep {c : Code} {P : Perm} {s s₁ s' : State} (hl : c.Loaded s.mem)
    (hP : Step c P s s₁) (h : HwIoStep s s') : Step c P s s' := by
  cases h with
  | step hs hr hpc hm =>
    cases hP with
    | exec hf hok hx1 hsp1 _ =>
      cases hs with
      | exec _ hd hxs =>
        rw [Code.fetchMem_eq hl hf] at hd
        cases hd
        rw [hxs] at hx1
        cases hx1
        exact .exec hf hok hxs hsp1 ⟨hr, hpc, fun x _ _ hi _ => hm x hi⟩

/-- A `P`-step is a machine step with some bytes havoced, when the image is 2-byte aligned (the pc
    is then too): the machine can step to `s₁`, and the `P`-step's result is `s₁` but for the bytes
    its `Perm.Havoc` frees. -/
theorem Step.toHw {c : Code} {P : Perm} {s s' : State} (hl : c.Loaded s.mem)
    (hb : c.Aligned) (h : Step c P s s') : ∃ s₁, HwStep s s₁ ∧ P.Havoc s s₁ s' := by
  cases h with
  | exec hf _ hxs _ hh =>
    refine ⟨_, .exec ?_ (Code.fetchMem_eq hl hf) hxs, hh⟩
    obtain ⟨g, hg, hf⟩ := List.exists_of_findSome?_eq_some hf
    have hbg := hb g hg
    unfold Seg.fetch at hf
    dsimp only at hf
    split at hf
    · rename_i hal
      unfold aligned at *
      have e : s.pc = (s.pc - g.base) + g.base := by bv_omega
      rw [e, BitVec.toNat_add]
      omega
    · cases hf

/-! ## The theorems -/

section
variable {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}

/-- Every state a machine execution reaches inside `D` still satisfies `Exec`. -/
theorem Exec.hw_run {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) : Exec c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | step hd hs _ ih =>
    unfold Exec NoCompiler.Core.Exec at h
    cases h with
    | done hq => exact absurd hd hq.1
    | step _ hex hall =>
      obtain ⟨s₁, h₁⟩ := hex
      have hstep := hs.toStep hl h₁
      exact ih (hall _ hstep) (hstep.loaded hp hl)

/-- No fault and memory safety: inside `D`, the machine can always step, and every step it
    can take is one `P` allows. -/
theorem Exec.hw_safe {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwRun D s t) (hd : D.mem t.pc) :
    (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := Exec.hw_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂⟩, fun t' h' => h'.toStep hlt h₁⟩

/-- Leaving `D` (returning), the postcondition holds. -/
theorem Exec.hw_final {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) (hf : ¬ D.mem t.pc) : Q t := by
  obtain ⟨ht, _⟩ := Exec.hw_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Termination: no machine execution stays in `D` forever. -/
theorem Exec.hw_terminates {s : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) :
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwStep (f n) (f (n + 1)) := by
  rintro ⟨f, hf0, hf⟩
  suffices ∀ u, Exec c P D Q u → ∀ k, f k = u → c.Loaded u.mem → False from
    this s h 0 hf0 hl
  intro u hu
  unfold Exec NoCompiler.Core.Exec at hu
  induction hu with
  | done hq =>
    intro k hk _
    obtain ⟨hd, _⟩ := hf k
    rw [hk] at hd
    exact hq.1 hd
  | step _ hex _ ih =>
    intro k hk hl'
    obtain ⟨_, h₁⟩ := hex
    obtain ⟨_, hs⟩ := hf k
    rw [hk] at hs
    have hstep := hs.toStep hl' h₁
    exact ih _ hstep (k + 1) rfl (hstep.loaded hp hl')

end

/-! ## The machine with its peripherals (unit U14a) -/

/-- A machine execution with peripherals from `s` to `t` whose every state before `t` is in `D`. -/
inductive HwIoRun (D : Dom) : State → State → Prop
  | refl {s : State} : HwIoRun D s s
  | step {s s₁ t : State} : D.mem s.pc → HwIoStep s s₁ → HwIoRun D s₁ t → HwIoRun D s t

/-- A machine step is a machine step with peripherals that leaves the window as it is. -/
theorem HwStep.toIo {s s' : State} (h : HwStep s s') : HwIoStep s s' :=
  .step h rfl rfl fun _ _ => rfl

section
variable {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}

/-- Every state a machine execution with peripherals reaches inside `D` still satisfies `Exec`. -/
theorem Exec.hwio_run {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwIoRun D s t) : Exec c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | step hd hs _ ih =>
    unfold Exec NoCompiler.Core.Exec at h
    cases h with
    | done hq => exact absurd hd hq.1
    | step _ hex hall =>
      obtain ⟨s₁, h₁⟩ := hex
      have hstep := hs.toStep hl h₁
      exact ih (hall _ hstep) (hstep.loaded hp hl)

/-- No fault and memory safety with peripherals: inside `D`, the machine can always step, and every
    step it can take, whatever the peripherals then do to the window, is one `P` allows. -/
theorem Exec.hwio_safe {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwIoRun D s t) (hd : D.mem t.pc) :
    (∃ t', HwIoStep t t') ∧ ∀ t', HwIoStep t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := Exec.hwio_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂.toIo⟩, fun t' h' => h'.toStep hlt h₁⟩

/-- Leaving `D` (returning) with peripherals, the postcondition holds. -/
theorem Exec.hwio_final {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwIoRun D s t) (hf : ¬ D.mem t.pc) : Q t := by
  obtain ⟨ht, _⟩ := Exec.hwio_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Termination with peripherals: no machine execution with peripherals stays in `D` forever. -/
theorem Exec.hwio_terminates {s : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) :
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwIoStep (f n) (f (n + 1)) := by
  rintro ⟨f, hf0, hf⟩
  suffices ∀ u, Exec c P D Q u → ∀ k, f k = u → c.Loaded u.mem → False from
    this s h 0 hf0 hl
  intro u hu
  unfold Exec NoCompiler.Core.Exec at hu
  induction hu with
  | done hq =>
    intro k hk _
    obtain ⟨hd, _⟩ := hf k
    rw [hk] at hd
    exact hq.1 hd
  | step _ hex _ ih =>
    intro k hk hl'
    obtain ⟨_, h₁⟩ := hex
    obtain ⟨_, hs⟩ := hf k
    rw [hk] at hs
    have hstep := hs.toStep hl' h₁
    exact ih _ hstep (k + 1) rfl (hstep.loaded hp hl')

end

/-- A verified function on the machine: entered as `Entry` says, with the precondition, the
    code loaded in memory and not writable under the function's permission, and an image whose
    segments are 2-byte aligned, every machine execution of it can step while in `D` and steps as the
    permission allows, ends in `Done` when it leaves `D`, and leaves `D` in finitely many
    steps. -/
theorem VerifiedImg.hw {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (hv : VerifiedImg c D entry sp) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwRun D s t → D.mem t.pc →
      (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwRun D s t → ¬ D.mem t.pc → sp.Done a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwStep (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hw_safe h hl hp hb hr hd, fun _ hr hf => Exec.hw_final h hl hp hr hf,
    Exec.hw_terminates h hl hp⟩

/-- A verified function on the machine with its peripherals (unit U14a): as `VerifiedImg.hw`, for
    the executions in which the peripheral window may change after every step (`HwIoStep`). -/
theorem VerifiedImg.hwio {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (hv : VerifiedImg c D entry sp) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwIoRun D s t → D.mem t.pc →
      (∃ t', HwIoStep t t') ∧ ∀ t', HwIoStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwIoRun D s t → ¬ D.mem t.pc → sp.Done a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwIoStep (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hwio_safe h hl hp hb hr hd, fun _ hr hf => Exec.hwio_final h hl hp hr hf,
    Exec.hwio_terminates h hl hp⟩

/-! ## The machine with its peripherals and the agents that write the shared regions (unit U15a) -/

/-- A machine step with peripherals and other agents from a state where `P` allows a step is a
    `P`-step, when the regions the agents write are among `P`'s shared regions: the bytes it changes
    besides the instruction's are bytes `Perm.Havoc` frees. -/
theorem HwEnvStep.toStep {c : Code} {P : Perm} {sh : List Region} {s s₁ s' : State}
    (hsh : ∀ x, (∃ r ∈ sh, r.mem x) → P.shMem x) (hl : c.Loaded s.mem)
    (hP : Step c P s s₁) (h : HwEnvStep sh s s') : Step c P s s' := by
  cases h with
  | step hs hr hpc hm =>
    cases hP with
    | exec hf hok hx1 hsp1 _ =>
      cases hs with
      | exec _ hd hxs =>
        rw [Code.fetchMem_eq hl hf] at hd
        cases hd
        rw [hxs] at hx1
        cases hx1
        exact .exec hf hok hxs hsp1 ⟨hr, hpc, fun x _ _ hi hs => hm x hi (fun h => hs (hsh x h))⟩

/-- A machine step is a machine step with peripherals and other agents that leaves every byte as it is. -/
theorem HwStep.toEnv {sh : List Region} {s s' : State} (h : HwStep s s') : HwEnvStep sh s s' :=
  .step h rfl rfl fun _ _ _ => rfl

/-- A machine execution with peripherals and other agents from `s` to `t` whose every state before `t`
    is in `D`. -/
inductive HwEnvRun (sh : List Region) (D : Dom) : State → State → Prop
  | refl {s : State} : HwEnvRun sh D s s
  | step {s s₁ t : State} : D.mem s.pc → HwEnvStep sh s s₁ → HwEnvRun sh D s₁ t → HwEnvRun sh D s t

section
variable {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}

/-- Every state such an execution reaches inside `D` still satisfies `Exec`. -/
theorem Exec.hwenv_run {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwEnvRun P.sh D s t) : Exec c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | step hd hs _ ih =>
    unfold Exec NoCompiler.Core.Exec at h
    cases h with
    | done hq => exact absurd hd hq.1
    | step _ hex hall =>
      obtain ⟨s₁, h₁⟩ := hex
      have hstep := hs.toStep (fun _ h => h) hl h₁
      exact ih (hall _ hstep) (hstep.loaded hp hl)

/-- No fault and memory safety with peripherals and other agents: inside `D`, the machine can always
    step, and every step it can take, whatever the peripherals and the agents then write to the window
    and the shared regions, is one `P` allows. -/
theorem Exec.hwenv_safe {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : c.Aligned) (hr : HwEnvRun P.sh D s t) (hd : D.mem t.pc) :
    (∃ t', HwEnvStep P.sh t t') ∧ ∀ t', HwEnvStep P.sh t t' → Step c P t t' := by
  obtain ⟨ht, hlt⟩ := Exec.hwenv_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    obtain ⟨t₂, h₂, -⟩ := h₁.toHw hlt hb
    exact ⟨⟨t₂, h₂.toEnv⟩, fun t' h' => h'.toStep (fun _ h => h) hlt h₁⟩

/-- Leaving `D` (returning) with peripherals and other agents, the postcondition holds. -/
theorem Exec.hwenv_final {s t : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwEnvRun P.sh D s t) (hf : ¬ D.mem t.pc) : Q t := by
  obtain ⟨ht, _⟩ := Exec.hwenv_run h hl hp hr
  unfold Exec NoCompiler.Core.Exec at ht
  cases ht with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Termination with peripherals and other agents: no such execution stays in `D` forever. -/
theorem Exec.hwenv_terminates {s : State} (h : Exec c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) :
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwEnvStep P.sh (f n) (f (n + 1)) := by
  rintro ⟨f, hf0, hf⟩
  suffices ∀ u, Exec c P D Q u → ∀ k, f k = u → c.Loaded u.mem → False from
    this s h 0 hf0 hl
  intro u hu
  unfold Exec NoCompiler.Core.Exec at hu
  induction hu with
  | done hq =>
    intro k hk _
    obtain ⟨hd, _⟩ := hf k
    rw [hk] at hd
    exact hq.1 hd
  | step _ hex _ ih =>
    intro k hk hl'
    obtain ⟨_, h₁⟩ := hex
    obtain ⟨_, hs⟩ := hf k
    rw [hk] at hs
    have hstep := hs.toStep (fun _ h => h) hl' h₁
    exact ih _ hstep (k + 1) rfl (hstep.loaded hp hl')

end

/-- A verified function on the machine with its peripherals and the agents that write its shared
    regions (unit U15a): as `VerifiedImg.hwio`, for the executions in which the peripheral window and
    the shared regions of the function's permission (the global variables its signature names) may
    change after every step (`HwEnvStep`). -/
theorem VerifiedImg.hwenv {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (hv : VerifiedImg c D entry sp) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) (hb : c.Aligned) :
    (∀ t, HwEnvRun (sp.shared a s) D s t → D.mem t.pc →
      (∃ t', HwEnvStep (sp.shared a s) t t') ∧
        ∀ t', HwEnvStep (sp.shared a s) t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwEnvRun (sp.shared a s) D s t → ¬ D.mem t.pc → sp.Done a s t) ∧
    ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwEnvStep (sp.shared a s) (f n) (f (n + 1)) :=
  have h := hv a s he hpre
  ⟨fun _ hr hd => Exec.hwenv_safe h hl hp hb hr hd, fun _ hr hf => Exec.hwenv_final h hl hp hr hf,
    Exec.hwenv_terminates h hl hp⟩

end NoCompiler.RV32
