import NoCompiler.RV32.Frame

/-
A callee's run inside its caller's: the composition lemma of a call (phase5-widening-design.md, U9b-1).
The counterpart of `Reach.bind` and `VerifiedImg.call` of NoCompiler/Step.lean and
NoCompiler/Spec.lean (RV64).

The callee `g` is verified under its own permission `Pg` (its stack region is `[sp - stack_g, sp)`
for the sp at the call, its ranges are what its signature lends), and the caller runs under `P`.
A callee's run is a run of the caller when `Pg` nests in `P` (`Perm.Nest`: the callee's ranges and
stack region lie inside the caller's) and the callee's code is inside the caller's region. Two
things are not the same in the two relations, and both come down to the stack:

* `Step c Pg` is `Step c P` (`Step.nest_up`): the accesses allowed by `Pg` are allowed by `P`; the
  sp an instruction leaves is inside `Pg`'s bounds, so inside `P`'s; and the bytes `Pg` lets an sp
  change put below sp, or bring from below it (`Perm.lost`, `Perm.gained`), are among those `P`
  lets it.
* A `Step c P` from a state of the callee's run is a `Step c Pg` (`Step.nest_down`), which is what
  `Reach` needs, since `Reach` quantifies over every successor in the bigger relation. The havoc of
  `P` may free more bytes than `Pg`'s unless the sp stays between `Pg`'s bounds, which holds for
  every state of `Pg`'s run (`Step` requires `spOk`) and for its entry (`stack ≤ sp`); between these
  bounds `lost` and `gained` are the same sets for the two permissions.
* (unit U15a) The caller's shared regions (`Perm.sh`, its global variables) take any value after
  every step of the caller's relation, also while the callee runs, but not after a step of the
  callee's, whose permission does not have them. A callee's run is then not a caller's run as it
  stands. `Reach.widen` (the lemma `havoc_widen` of docs/rv32/u15-globals-design.md) closes the gap:
  a run under `Pg` gives a run under `Pg` with the caller's shared regions added (`Perm.widen`),
  ending in a state that agrees with an end state of the first run but for the added bytes
  (`Perm.Agree`), when the callee may not read those bytes (they miss its ranges, its stack region
  and the window). The instruction comes from the image and the havoc frees the added bytes, so the
  two runs step together; a load reads only bytes on which they agree.

The `spOk` of the callee is also the caller's (`Nest.spOk`), so a callee's step is a caller's step
under the bound the caller has.

Not part of the trusted base: the definitions a reader checks are in RV32/Step.lean and
RV32/Spec.lean; everything here is proved from them.
-/
namespace NoCompiler.RV32

/-! ## Regions inside regions -/

namespace Region
/-- `r` lies inside `r'`. -/
def within (r r' : Region) : Prop := (r.base - r'.base).toNat + r.size ≤ r'.size

theorem covers_of_within {r r' : Region} {a : Word} {n : Nat} (h : r.covers a n)
    (hw : r.within r') : r'.covers a n := by
  unfold covers within at *
  have e : a - r'.base = (a - r.base) + (r.base - r'.base) := by bv_omega
  rw [e, BitVec.toNat_add]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) n) (by omega)

theorem mem_of_within {r r' : Region} {x : Word} (h : r.mem x) (hw : r.within r') : r'.mem x := by
  have hc : r.covers x 1 := by unfold covers; unfold mem at h; omega
  have := covers_of_within hc hw
  unfold covers at this; unfold mem; omega

/-- A region that does not reach 2^32 holds the words between its ends, as numbers. -/
theorem mem_iff {r : Region} (h : r.base.toNat + r.size ≤ 2 ^ 32) {x : Word} :
    r.mem x ↔ r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size := by
  unfold mem
  rw [BitVec.toNat_sub]
  have := x.isLt
  have := r.base.isLt
  omega
end Region

/-! ## A callee's permission inside its caller's -/

/-- The permission `Pg` of a callee fits in the caller's `P`: each of its ranges lies inside one
    of the caller's (a read-only one inside any, a writable one inside a writable one), and its
    stack region lies inside the caller's. Both stack regions stay below 2^32 (a region from
    `Spec.stackRegion` does when the stack fits below sp), so they are intervals of numbers. -/
structure Perm.Nest (Pg P : Perm) : Prop where
  rd : ∀ r ∈ Pg.rd, ∃ r' ∈ P.rd ++ P.wr, r.within r'
  wr : ∀ r ∈ Pg.wr, ∃ r' ∈ P.wr, r.within r'
  gStk : Pg.stk.base.toNat + Pg.stk.size < 2 ^ 32
  pStk : P.stk.base.toNat + P.stk.size < 2 ^ 32
  lo : P.stk.base.toNat ≤ Pg.stk.base.toNat
  hi : Pg.stk.base.toNat + Pg.stk.size ≤ P.stk.base.toNat + P.stk.size
  /-- (unit U15a) The callee's shared bytes are the caller's. -/
  sh : ∀ x, Pg.shMem x → P.shMem x

namespace Perm

theorem top_toNat {P : Perm} (h : P.stk.base.toNat + P.stk.size < 2 ^ 32) :
    P.top.toNat = P.stk.base.toNat + P.stk.size := by
  unfold Perm.top
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable {Pg P : Perm}

theorem Nest.stk_mem (h : Pg.Nest P) {x : Word} (hm : Pg.stk.mem x) : P.stk.mem x := by
  rw [Region.mem_iff (by have := h.gStk; omega)] at hm
  rw [Region.mem_iff (by have := h.pStk; omega)]
  have := h.lo; have := h.hi
  omega

theorem Nest.stackAt (h : Pg.Nest P) {sp x : Word} (hs : Pg.stackAt sp x) : P.stackAt sp x :=
  ⟨h.stk_mem hs.1, hs.2⟩

theorem Nest.readableAt (h : Pg.Nest P) {sp x : Word} (hr : Pg.readableAt sp x) :
    P.readableAt sp x := by
  rcases hr with ⟨r, hr, hm⟩ | hs
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r', hr', hw⟩ := h.rd r hr
      exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
    · obtain ⟨r', hr', hw⟩ := h.wr r hr
      exact Or.inl ⟨r', List.mem_append_right _ hr', Region.mem_of_within hm hw⟩
  · exact Or.inr (h.stackAt hs)

theorem Nest.writableAt (h : Pg.Nest P) {sp x : Word} (hr : Pg.writableAt sp x) :
    P.writableAt sp x := by
  rcases hr with ⟨r, hr, hm⟩ | hs
  · obtain ⟨r', hr', hw⟩ := h.wr r hr
    exact Or.inl ⟨r', hr', Region.mem_of_within hm hw⟩
  · exact Or.inr (h.stackAt hs)

theorem Nest.instrOk (h : Pg.Nest P) {i : Instr} {s : State} (hok : InstrOk Pg i s) :
    InstrOk P i s := by
  cases i with
  | load op rd rs1 off => exact hok.imp_left fun hok j hj => h.readableAt (hok j hj)
  | store op rs1 rs2 off => exact hok.imp_left fun hok j hj => h.writableAt (hok j hj)
  | csr op rd src c => exact hok
  | _ => trivial

/-- The sp bounds of the callee are the caller's. -/
theorem Nest.spOk (h : Pg.Nest P) {v : Word} (hv : Pg.spOk v) : P.spOk v := by
  unfold Perm.spOk at *
  rw [top_toNat h.gStk] at hv
  rw [top_toNat h.pStk]
  have := h.lo; have := h.hi
  omega

/-- Bytes the callee's sp change takes below sp are bytes the caller's does. -/
theorem Nest.lost (h : Pg.Nest P) {sp sp' x : Word} (hl : Pg.lost sp sp' x) : P.lost sp sp' x :=
  ⟨h.stackAt hl.1, fun hs => hl.2 ⟨hl.1.1, hs.2⟩⟩

/-- Bytes the callee's sp change brings from below sp are bytes the caller's does. -/
theorem Nest.gained (h : Pg.Nest P) {sp sp' x : Word} (hg : Pg.gained sp sp' x) :
    P.gained sp sp' x :=
  ⟨fun hs => hg.1 ⟨hg.2.1, hs.2⟩, h.stackAt hg.2⟩

/-- Between the callee's bounds, the caller's lost bytes are the callee's. -/
theorem Nest.lost_rev (h : Pg.Nest P) {sp sp' x : Word} (h1 : Pg.spOk sp) (h2 : Pg.spOk sp')
    (hl : P.lost sp sp' x) : Pg.lost sp sp' x := by
  unfold Perm.spOk at h1 h2
  rw [top_toNat h.gStk] at h1 h2
  obtain ⟨⟨hmx, hsx⟩, hn⟩ := hl
  have hlt : x.toNat < sp'.toNat := by
    rcases Nat.lt_or_ge x.toNat sp'.toNat with hlt | hge
    · exact hlt
    · exact absurd ⟨hmx, hge⟩ hn
  have hm : Pg.stk.mem x := by
    rw [Region.mem_iff (by have := h.gStk; omega)]
    omega
  exact ⟨⟨hm, hsx⟩, fun hs => by have := hs.2; omega⟩

/-- Between the callee's bounds, the caller's gained bytes are the callee's. -/
theorem Nest.gained_rev (h : Pg.Nest P) {sp sp' x : Word} (h1 : Pg.spOk sp) (h2 : Pg.spOk sp')
    (hg : P.gained sp sp' x) : Pg.gained sp sp' x := by
  unfold Perm.spOk at h1 h2
  rw [top_toNat h.gStk] at h1 h2
  obtain ⟨hn, hmx, hsx⟩ := hg
  have hlt : x.toNat < sp.toNat := by
    rcases Nat.lt_or_ge x.toNat sp.toNat with hlt | hge
    · exact hlt
    · exact absurd ⟨hmx, hge⟩ hn
  have hm : Pg.stk.mem x := by
    rw [Region.mem_iff (by have := h.gStk; omega)]
    omega
  exact ⟨fun hs => by have := hs.2; omega, hm, hsx⟩

end Perm

/-! ## The callee's steps are the caller's -/

/-- A step under the callee's permission is a step under the caller's. -/
theorem Step.nest_up {c : Code} {Pg P : Perm} {s s' : State} (hN : Pg.Nest P)
    (h : Step c Pg s s') : Step c P s s' := by
  cases h with
  | exec hf hok hx hsp hh =>
    exact .exec hf (hN.instrOk hok) hx (hN.spOk hsp)
      ⟨hh.regs, hh.pc, fun x h1 h2 h3 h4 =>
        hh.mem x (fun hl => h1 (hN.lost hl)) (fun hg => h2 (hN.gained hg)) h3 (fun hs => h4 (hN.sh x hs))⟩

/-- A step under the caller's permission from a state where the callee has a step, with the sp
    inside the callee's bounds and the caller's shared bytes among the callee's, is the callee's
    step. -/
theorem Step.nest_down {c : Code} {Pg P : Perm} {s s₁ s' : State} (hN : Pg.Nest P)
    (hsh : ∀ x, P.shMem x → Pg.shMem x)
    (hs : Pg.spOk (s.reg Reg.sp)) (h₁ : Step c Pg s s₁) (h' : Step c P s s') : Step c Pg s s' := by
  cases h₁ with
  | exec hf hok hx hsp hh =>
    cases h' with
    | exec hf' hok' hx' hsp' hh' =>
      rw [hf] at hf'
      cases hf'
      rw [hx] at hx'
      cases hx'
      exact .exec hf hok hx hsp ⟨hh'.regs, hh'.pc, fun x h1 h2 h3 h4 =>
        hh'.mem x (fun hl => h1 (hN.lost_rev hs hsp hl)) (fun hg => h2 (hN.gained_rev hs hsp hg)) h3
          (fun hp => h4 (hsh x hp))⟩

/-! ## Composition -/

/-- **Sequential composition across a call.** A run under the callee's permission `Pg` inside the
    callee's region `Dg`, started with sp inside the callee's bounds (`Perm.spOk`), continues
    under the caller's permission `P` inside the caller's region `D` (which holds `Dg`), when the
    two have the same shared bytes: from every way the callee's run ends, `k` finishes it. -/
theorem Reach.bind {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {s : State}
    (h : Reach c Pg Dg Q₁ s) (hN : Pg.Nest P) (hsh : ∀ x, P.shMem x → Pg.shMem x) (hD : Dg.sub D)
    (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ s', Q₁ s' → Reach c P D Q₂ s') : Reach c P D Q₂ s := by
  induction h with
  | done hq => exact k _ hq
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    refine .step (hD _ hd) ⟨s₁, h₁.nest_up hN⟩ (fun s' h' => ?_)
    have h'' := Step.nest_down hN hsh hsp h₁ h'
    obtain ⟨d, hf⟩ : ∃ d, c.fetch _ = some d := by
      cases h₁ with
      | exec hf => exact ⟨_, hf⟩
    obtain ⟨s₂, -, hspok, hh⟩ := Step.inv hf h''
    exact ih s' h'' (by simp only [State.reg, hh.regs]; exact hspok)

/-! ## Widening the havoc of a run (unit U15a) -/

namespace Perm

/-- `P` with the regions `hs` added to its shared regions. -/
def widen (P : Perm) (hs : List Region) : Perm := { P with sh := P.sh ++ hs }

/-- A byte that widening `P` by `hs` frees and `P` did not: in a region of `hs`, not shared in `P`. -/
def New (P : Perm) (hs : List Region) (x : Word) : Prop := (∃ r ∈ hs, r.mem x) ∧ ¬ P.shMem x

/-- Two states alike but for the bytes that widening `P` by `hs` newly frees. -/
structure Agree (P : Perm) (hs : List Region) (u u' : State) : Prop where
  regs : u.regs = u'.regs
  pc : u.pc = u'.pc
  mem : ∀ x, ¬ P.New hs x → u.mem x = u'.mem x
  /-- (unit U19a) A CSR read puts the CSR into a register. -/
  csr : u.csr = u'.csr

variable {P : Perm} {hs : List Region}

theorem Agree.refl (u : State) : P.Agree hs u u := ⟨rfl, rfl, fun _ _ => rfl, rfl⟩

theorem Agree.symm {u u' : State} (h : P.Agree hs u u') : P.Agree hs u' u :=
  ⟨h.regs.symm, h.pc.symm, fun x hx => (h.mem x hx).symm, h.csr.symm⟩

theorem Agree.reg {u u' : State} (h : P.Agree hs u u') (r : Reg) : u.reg r = u'.reg r := by
  simp only [State.reg, h.regs]

theorem Agree.setReg {u u' : State} (h : P.Agree hs u u') {r : Reg} {v : Word} :
    P.Agree hs (u.setReg r v) (u'.setReg r v) := by
  unfold State.setReg
  split
  · exact h
  · exact ⟨by simp only [h.regs], h.pc, h.mem, h.csr⟩

theorem Agree.setPc {u u' : State} (h : P.Agree hs u u') {p : Word} :
    P.Agree hs (u.setPc p) (u'.setPc p) := ⟨h.regs, rfl, h.mem, h.csr⟩

theorem Agree.setCsr {u u' : State} (h : P.Agree hs u u') {c : BitVec 12} {v : Word} :
    P.Agree hs (u.setCsr c v) (u'.setCsr c v) :=
  ⟨h.regs, h.pc, h.mem, by simp only [State.setCsr, h.csr]⟩

theorem Agree.jumpTo {u u' v : State} (h : P.Agree hs u u') {t : Word}
    (hj : NoCompiler.RV32.jumpTo u t = some v) :
    ∃ v', NoCompiler.RV32.jumpTo u' t = some v' ∧ P.Agree hs v v' := by
  unfold NoCompiler.RV32.jumpTo at hj ⊢
  split at hj
  · cases hj
    exact ⟨_, if_pos ‹_›, h.setPc⟩
  · cases hj

theorem widen_shMem {x : Word} : (P.widen hs).shMem x ↔ P.shMem x ∨ ∃ r ∈ hs, r.mem x := by
  unfold shMem widen
  simp only [List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, hm⟩
    · exact .inl ⟨r, hr, hm⟩
    · exact .inr ⟨r, hr, hm⟩
  · rintro (⟨r, hr, hm⟩ | ⟨r, hr, hm⟩)
    · exact ⟨r, .inl hr, hm⟩
    · exact ⟨r, .inr hr, hm⟩

end Perm

/-- What an instruction may do depends on the registers only. -/
theorem instrOk_of_regs {P : Perm} {i : Instr} {s s' : State} (h : s.regs = s'.regs)
    (hok : InstrOk P i s) : InstrOk P i s' := by
  obtain ⟨regs, pc, m, cs⟩ := s
  obtain ⟨regs', pc', m', cs'⟩ := s'
  dsimp only at h
  subst h
  cases i <;> exact hok

theorem loadVal_congr {op : LdOp} {m m' : Word → Byte} {a : Word}
    (h : ∀ i, i < op.width → m (a + BitVec.ofNat 32 i) = m' (a + BitVec.ofNat 32 i)) :
    loadVal op m a = loadVal op m' a := by
  cases op <;> simp only [loadVal, LdOp.width] at h ⊢ <;> rw [readLE_congr m m' _ a h]

/-- A store writes the same byte at `x` into two memories that agree at `x`. -/
theorem writeLE_congr {m m' : Word → Byte} {x : Word} (h : m x = m' x) :
    ∀ (n : Nat) (a : Word) (v : Nat), writeLE m a v n x = writeLE m' a v n x
  | 0, _, _ => h
  | n + 1, a, v => by
    simp only [writeLE]
    by_cases hx : x = a
    · simp only [hx, ite_true]
    · simp only [hx, ite_false]
      exact writeLE_congr h n (a + 1) (v / 256)

/-- One instruction from two states alike but for the newly freed bytes, which the permission does
    not let it read: the second state steps too, and the results are alike in the same way. -/
theorem exec_agree {P : Perm} {hs : List Region}
    (hX : ∀ x, P.New hs x → (¬ ∃ r ∈ P.rd ++ P.wr, r.mem x) ∧ ¬ P.stk.mem x ∧ ¬ ioMem x)
    {i : Instr} {len : Nat} {u u' v : State} (hag : P.Agree hs u u') (hok : InstrOk P i u)
    (h : exec i len u = some v) : ∃ v', exec i len u' = some v' ∧ P.Agree hs v v' := by
  obtain ⟨regs, pc, m, cs⟩ := u
  obtain ⟨regs', pc', m', cs'⟩ := u'
  obtain ⟨hr, hp, hm, hc⟩ := hag
  dsimp only at hr hp hm hc
  subst hr hp hc
  have hag : P.Agree hs ⟨regs, pc, m, cs⟩ ⟨regs, pc, m', cs⟩ := ⟨rfl, rfl, hm, rfl⟩
  cases i with
  | lui rd imm => cases h; exact ⟨_, rfl, hag.setReg.setPc⟩
  | auipc rd imm => cases h; exact ⟨_, rfl, hag.setReg.setPc⟩
  | jal rd off => exact hag.setReg.jumpTo h
  | jalr rd rs1 off => exact hag.setReg.jumpTo h
  | branch op rs1 rs2 off =>
    have e : ∀ mm : Word → Byte, exec (.branch op rs1 rs2 off) len ⟨regs, pc, mm, cs⟩ =
        if evalBr op (State.reg ⟨regs, pc, m, cs⟩ rs1) (State.reg ⟨regs, pc, m, cs⟩ rs2) then
          jumpTo ⟨regs, pc, mm, cs⟩ (pc + off.signExtend 32)
        else some (State.setPc ⟨regs, pc, mm, cs⟩ (pc + BitVec.ofNat 32 len)) := fun _ => rfl
    rw [e] at h
    rw [e]
    by_cases hc : evalBr op (State.reg ⟨regs, pc, m, cs⟩ rs1) (State.reg ⟨regs, pc, m, cs⟩ rs2) = true
    · rw [if_pos hc] at h ⊢
      exact hag.jumpTo h
    · rw [if_neg hc] at h ⊢
      cases h
      exact ⟨_, rfl, hag.setPc⟩
  | load op rd rs1 off =>
    have hl : loadVal op m (ea ⟨regs, pc, m, cs⟩ rs1 off) = loadVal op m' (ea ⟨regs, pc, m, cs⟩ rs1 off) := by
      refine loadVal_congr fun j hj => hm _ fun hn => ?_
      rcases hok with hok | ⟨hw, hio⟩
      · rcases hok j hj with hrd | hst
        · exact (hX _ hn).1 hrd
        · exact (hX _ hn).2.1 hst.1
      · exact (hX _ hn).2.2 (hio j (hw ▸ hj))
    simp only [exec] at h ⊢
    split at h
    · rename_i hal
      cases h
      refine ⟨_, if_pos hal, ?_⟩
      rw [hl]
      exact hag.setReg.setPc
    · cases h
  | store op rs1 rs2 off =>
    simp only [exec] at h ⊢
    split at h
    · rename_i hal
      cases h
      exact ⟨_, if_pos hal, rfl, rfl, fun x hx => writeLE_congr (hm x hx) _ _ _, rfl⟩
    · cases h
  | iop op rd rs1 imm => cases h; exact ⟨_, rfl, hag.setReg.setPc⟩
  | shift op rd rs1 sh => cases h; exact ⟨_, rfl, hag.setReg.setPc⟩
  | rop op rd rs1 rs2 => cases h; exact ⟨_, rfl, hag.setReg.setPc⟩
  | csr op rd src c =>
    cases h
    refine ⟨_, rfl, ?_⟩
    cases op.writes src
    · exact hag.setReg.setPc
    · exact hag.setCsr.setReg.setPc

/-- **Widening the havoc (the lemma `havoc_widen`, unit U15a).** A run under `P` gives a run under `P`
    with the regions `hs` added to its shared bytes, when `P` does not let the run read the bytes this
    newly frees (they miss its ranges, its stack region and the peripheral window): every way the
    widened run ends agrees, but for those bytes, with a way the first run ends. Fetching reads the
    image, not memory; a load reads only bytes on which the two runs agree; the havoc of the first run
    copies the second's on the bytes both may havoc. -/
theorem Reach.widen {c : Code} {P : Perm} {hs : List Region} {D : Dom} {Q : State → Prop}
    (hX : ∀ x, P.New hs x → (¬ ∃ r ∈ P.rd ++ P.wr, r.mem x) ∧ ¬ P.stk.mem x ∧ ¬ ioMem x)
    {s : State} (h : Reach c P D Q s) :
    ∀ s', P.Agree hs s s' → Reach c (P.widen hs) D (fun t => ∃ u, P.Agree hs u t ∧ Q u) s' := by
  classical
  induction h with
  | done hq => exact fun s' ha => .done ⟨_, ha, hq⟩
  | @step s hd hex _ ih =>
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
          rw [if_neg (by rintro (h | h | h | h) <;> contradiction)]⟩
        have hsps : s'.reg Reg.sp = s.reg Reg.sp := (ha.reg _).symm
        have hspv : v₁'.reg Reg.sp = v₁.reg Reg.sp := hag1.reg _
        have hst : Step c P s t :=
          .exec (by rw [ha.pc]; exact hf') (instrOk_of_regs ha.symm.regs hok0) hx1
            (by rw [← hspv]; exact hsp') hht
        refine ih t hst t' ⟨hag1.regs.symm.trans hh'.regs.symm, hag1.pc.symm.trans hh'.pc.symm,
          fun x hx => ?_, rfl⟩
        show (if free x then t'.mem x else v₁.mem x) = t'.mem x
        by_cases hfr : free x
        · rw [if_pos hfr]
        · rw [if_neg hfr]
          have hsh : ¬ P.shMem x := fun h => hfr (.inr (.inr (.inr h)))
          rw [(hag1.mem x hx).symm]
          refine (hh'.mem x ?_ ?_ (fun h => hfr (.inr (.inr (.inl h)))) ?_).symm
          · rw [hsps, hspv]; exact fun h => hfr (.inl h)
          · rw [hsps, hspv]; exact fun h => hfr (.inr (.inl h))
          · intro hw
            rcases Perm.widen_shMem.1 hw with h | h
            · exact hsh h
            · exact hx ⟨h, hsh⟩

/-- **The call rule.** A verified callee, entered in state `s` under its precondition, inside a
    caller with region `D` (which holds the callee's) and permission `P` (which holds the
    callee's, `Perm.Nest`, and whose shared bytes are the callee's): the caller continues from every
    way the callee can end, knowing what `Done` says and that every byte the callee's permission does
    not let it write is as it was. -/
theorem VerifiedImg.call {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α} {P : Perm}
    {Q : State → Prop} {s : State} (hg : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).Nest P) (hsh : ∀ x, P.shMem x → (sp.perm a s).shMem x)
    (k : ∀ s', sp.Done a s s' → (∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) →
      Reach c P D Q s') : Reach c P D Q s :=
  Reach.bind (hg.frame a s he hpre) hN hsh hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun s' ⟨_, hd, hm⟩ => k s' hd hm)

/-- **The call rule with the caller's shared bytes (unit U15a).** As `VerifiedImg.call`, for a caller
    whose shared regions (its global variables) the callee's permission need not have: they may change
    while the callee runs. The callee's permission must not let it read the bytes this adds (they miss
    its ranges, its stack region and the peripheral window). The caller continues from every state the
    callee can end in, which agrees, but for those bytes, with a state `u` that `Done` describes and
    in which every byte the callee's permission does not let it write is as it was. -/
theorem VerifiedImg.call_widen {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α}
    {P : Perm} {Q : State → Prop} {s : State} (hg : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).Nest P)
    (hX : ∀ x, (sp.perm a s).New P.sh x → (¬ ∃ r ∈ (sp.perm a s).rd ++ (sp.perm a s).wr, r.mem x) ∧
      ¬ (sp.perm a s).stk.mem x ∧ ¬ ioMem x)
    (k : ∀ s', (∃ u, (sp.perm a s).Agree P.sh u s' ∧ sp.Done a s u ∧
      ∀ x, ¬ (sp.perm a s).writable x → u.mem x = s.mem x) → Reach c P D Q s') :
    Reach c P D Q s := by
  have hw := Reach.widen hX (hg.frame a s he hpre) s (Perm.Agree.refl s)
  refine Reach.bind hw ⟨hN.rd, hN.wr, hN.gStk, hN.pStk, hN.lo, hN.hi, fun x hx => ?_⟩
    (fun x hx => Perm.widen_shMem.2 (.inr hx)) hD
    (Spec.spOk_of_bounds rfl hn (Nat.le_refl _) (Nat.sub_le _ _))
    (fun s' ⟨u, hag, hf, hd, hm⟩ => ?_)
  · rcases Perm.widen_shMem.1 hx with h | h
    · exact hN.sh x h
    · exact h
  · refine Core.Reach.mono (fun _ h => h) (k s' ⟨u, hag, hd, hm⟩)

end NoCompiler.RV32
