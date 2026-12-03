import NoCompiler.RV32.Sound.Entry

/-
The precondition of an accepted signature is satisfiable: `Meets` is not vacuous.

`Meets c D entry T σ` says that every entry state satisfying `σ`'s precondition runs well. If no
state satisfied the precondition (a constraint such as `0 < 0`), `Meets` would hold for any code,
and a proof of it would say nothing. `Fn.pre_sat` states the other half: for a record the
checker accepts, some state is an entry state (`Entry`) with the precondition (`Sig.spec σ T`'s
`pre`), for every meaning `T` of tokens.

The witness is a `Wit`: a valuation of the parameters (a list of pairs, 0 for the rest), an sp
and an ra. The entry state it builds has `pc = entry`, ra and sp as given, each `in` register
holding its expression's value, and every byte 0. `Fn.satOk w` is a `Bool` made of finite and
integer tests, so `decide +kernel` settles it on a concrete witness; `Fn.pre_sat` turns it into the
precondition. What it avoids deciding is the quantifier over addresses: the borrowed ranges are
read-only (`Fn.borrowOk`), so they are never exclusive and `Separated` is vacuous, and a range
meets the stack region only if their integer intervals meet (`mem_nat`), which `satOk` tests.

`T` does not occur in the witness: the profile (`sigOk`) has no tokens and no heap capabilities,
so `Cap.valid` never reads it.

Not trusted: nothing here is read to believe a result; the statement of `pre_sat` (in the
generated module) is, and it is the one in the docs (docs/isa/trust.md, RV32).
-/
namespace NoCompiler.RV32
open NoCompiler.Typed (IExpr Constr Var Val)

/-- A candidate entry state: the valuation of the parameters, the stack pointer and the return
    address. -/
structure Wit where
  vals : List (Nat × Int)
  sp : Word
  ra : Word

namespace Wit

/-- The valuation: the listed value (the first pair for the variable), else 0. -/
def val (w : Wit) : Val := fun x => ((w.vals.find? (·.1 == x)).map (·.2)).getD 0

/-- The entry state: `pc = entry`, ra and sp as given, each `in` register at its expression's value
    (the first for the register), every other register and every byte 0. -/
def state (w : Wit) (σ : Typed.Sig) (entry : Word) : State :=
  { regs := fun r =>
      if r = Reg.ra then w.ra else if r = Reg.sp then w.sp else
        match σ.inRegs.find? (fun p => p.1 == r) with
        | some p => BitVec.ofInt 32 (p.2.eval w.val)
        | none => 0
    pc := entry
    mem := fun _ => 0 }

theorem state_pc (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).pc = e := rfl

theorem state_ra (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).reg Reg.ra = w.ra := by
  simp [state, State.reg, Reg.ra]

theorem state_sp (w : Wit) (σ : Typed.Sig) (e : Word) : (w.state σ e).reg Reg.sp = w.sp := by
  simp [state, State.reg, Reg.sp, Reg.ra]

end Wit

/-- No wrap-around: a word of the region `[y, y + n)` of the address space (`Region.mem`) lies in
    it as a natural number, when the region does not run past 2^32. -/
theorem mem_nat {x y : Word} {n : Nat} (hy : y.toNat + n ≤ 2 ^ 32) (h : (x - y).toNat < n) :
    y.toNat ≤ x.toNat ∧ x.toNat < y.toNat + n := by
  have hx := x.isLt
  have hy' := y.isLt
  rw [BitVec.toNat_sub] at h
  omega

namespace Fn
variable (f : Fn)

/-- The tests the witness has to pass (see the file comment): the `in` registers, the entry
    constraint, every capability's range in the address space and clear of the stack region, the
    stack below sp, sp 16-aligned, ra 2-aligned and outside the code. -/
def satOk (w : Wit) : Bool :=
  let σ := f.sig
  let ι := w.val
  let s := w.state σ f.entry
  σ.inRegs.all (fun p => decide (((s.reg p.1).toNat : Int) % 2 ^ 32 = p.2.eval ι % 2 ^ 32)) &&
  σ.pre.eval ι &&
  σ.entryCaps.all (fun c => match c.kind with
    | .bytes x => decide (0 ≤ x.base.eval ι ∧ 0 ≤ x.len.eval ι ∧
        x.base.eval ι + x.len.eval ι ≤ 2 ^ 32)
    | .token _ => false) &&
  decide (σ.stack ≤ w.sp.toNat) &&
  σ.entryCaps.all (fun c => match c.kind with
    | .bytes x => decide (σ.stack = 0 ∨ x.len.eval ι = 0 ∨
        x.base.eval ι + x.len.eval ι ≤ (w.sp.toNat : Int) - σ.stack ∨
        (w.sp.toNat : Int) ≤ x.base.eval ι)
    | .token _ => false) &&
  decide (aligned w.sp 16) && decide (aligned w.ra 2) &&
  decide (¬ Dom.mem [(f.entry, 2 * f.size)] w.ra)

end Fn

/-- A borrowed capability of the profile, as `satOk` reads it. -/
theorem entryCap_shape {f : Fn} (hs : f.sigOk = true) {c : Typed.Cap} (hc : c ∈ f.sig.entryCaps) :
    c.guard = .tt ∧ ∃ x, c.kind = .bytes x ∧ x.heap = false ∧ x.fields = [] ∧
      c.exclusive = false := by
  rw [entryCaps_eq hs] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hg, x, hk, hh, hf, hex, -⟩ := cap_shape hs hb
  exact ⟨hg, x, hk, hh, hf, hex⟩

/-- **The precondition of an accepted signature is satisfiable.** For an accepted record and a
    witness that passes `satOk`, some state is an entry state of the function (in the code region
    `Meets` uses) with the signature's precondition, for every meaning of tokens. -/
theorem Fn.pre_sat (f : Fn) (c : Code) (T : TokEnv) (hchk : f.check c = true) (w : Wit)
    (hw : f.satOk w = true) :
    ∃ (a : Typed.Val × TokFp) (s : State),
      Entry [(f.entry, 2 * f.size)] f.entry s ∧ (Sig.spec f.sig T).pre a s := by
  unfold Fn.check at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hst, -⟩, -⟩, -⟩ := hchk
  have hs := (structOk_spec hst).1
  unfold Fn.satOk at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hregs, hpre⟩, hrng⟩, hstk⟩, hdis⟩, hsp⟩, hra⟩, hD⟩ := hw
  refine ⟨(w.val, fun _ => []), w.state f.sig f.entry, ⟨Wit.state_pc .., ?_, ?_, ?_⟩, ?_⟩
  · rw [Wit.state_ra]; exact hD
  · rw [Wit.state_ra]; exact hra
  · rw [Wit.state_sp]; exact hsp
  · show Sig.Pre f.sig T w.val (fun _ => []) _
    refine ⟨fun p hp => hregs p hp, hpre, fun c hc => ?_, fun i j hi hj _ hex => ?_, fun c hc x hx => ?_, ?_⟩
    · obtain ⟨hg, x, hk, hh, hf, -⟩ := entryCap_shape hs hc
      have := hrng c hc
      rw [(cap_valid_iff hg hk hf hh)]
      simpa [hk] using this
    · have hm : f.sig.entryCaps[i] ∈ f.sig.entryCaps := List.getElem_mem hi
      obtain ⟨-, -, -, -, -, he⟩ := entryCap_shape hs hm
      rw [he] at hex
      exact absurd hex (by decide)
    · intro hmem
      obtain ⟨hg, b, hk, hh, hf, -⟩ := entryCap_shape hs hc
      have hr := hrng c hc
      have hd := hdis c hc
      simp only [hk, decide_eq_true_eq] at hr hd
      obtain ⟨r, hr', hrm⟩ := hx
      have hreg : Cap.regions w.val (fun _ => []) c = [BytesCap.region w.val b] := by
        simp [Cap.regions, hg, hk, Typed.Constr.eval]
      rw [hreg] at hr'
      have hr'' : r = BytesCap.region w.val b := List.mem_singleton.1 hr'
      subst hr''
      obtain ⟨h0, h1, h2⟩ := hr
      have hmem' : (x - (w.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack := by
        have := hmem
        simp only [Spec.stackRegion, Wit.state_sp, Region.mem] at this
        exact this
      have hrm' : (x - BitVec.ofInt 32 (b.base.eval w.val)).toNat < (b.len.eval w.val).toNat := hrm
      have hy2 : (BitVec.ofInt 32 (b.base.eval w.val)).toNat = (b.base.eval w.val % 2 ^ 32).toNat := by
        simp [BitVec.toNat_ofInt]
      have hy1 : (w.sp - BitVec.ofNat 32 f.sig.stack).toNat = w.sp.toNat - f.sig.stack := by
        have := w.sp.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have a1 := mem_nat (x := x) (y := w.sp - BitVec.ofNat 32 f.sig.stack) (n := f.sig.stack)
        (by have := w.sp.isLt; omega) hmem'
      rw [hy1] at a1
      have hlen : 0 < (b.len.eval w.val).toNat := by omega
      have a2 := mem_nat (x := x) (y := BitVec.ofInt 32 (b.base.eval w.val))
        (n := (b.len.eval w.val).toNat) (by rw [hy2]; omega) hrm'
      rw [hy2] at a2
      have := x.isLt
      omega
    · show f.sig.stack ≤ ((w.state f.sig f.entry).reg Reg.sp).toNat
      rw [Wit.state_sp]; exact hstk

end NoCompiler.RV32
