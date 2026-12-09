import NoCompiler.RV32.Spec
import NoCompiler.Typed.Sem

/-
The meaning ⟦σ⟧ of a signature on RV32 (ILP32): D1–D5 of NoCompiler/Typed/Sem.lean stated for
32-bit words and addresses, as a `Spec` for `VerifiedImg`.

Part of the trusted base of an RV32 result: what a checked or proved function guarantees is
exactly what this file and `Typed/Lang.lean` (the syntax of signatures) say. Source:
NoCompiler/Typed/Sem.lean (RV64) and A64/Sem.lean, with every width and bound that Typed/Sem.lean
fixes at 64 bits read at 32 (docs/rv32/phase4-design.md, common item 2). This file imports the
RV64 model only through `Typed/Lang.lean` and `Typed/Sem.lean`, for the syntax (`IExpr`,
`Constr`, `Cap`, `Sig`) and a few definitions on it that do not mention a machine; nothing of
RV64's `State`, `Region`, `Word` is used.

What is shared with Typed/Sem.lean, unchanged: `heapTok`, `Cap.exclusive`, `Sig.entryCaps`,
`Sig.exitCaps`, `Sig.fresh` and `Borrow.exitCap`. They speak of the syntax only. What is stated again here,
because it speaks of a word, an address or a region: `HasInt`, `TokDef` and the token
environment, the region of a capability, its footprint, validity and separation, the pool,
`Sig.Pre`, `Sig.Post` and `Sig.spec`.

Entry (P1–P6): `Entry` gives P1 (pc at the entry, `ra` 2-aligned and outside the function)
and 16 ∣ sp; `pre` gives the rest: registers as `in` says, the entry constraint, every
`borrow`/`take` capability valid, the capabilities separated, none of them meeting the stack
region, and the stack fitting below sp; and (unit U14a) neither a capability nor the stack region
meeting the peripheral window.

During the run: the permission is one region per capability (read-only for `ro`, writable for
`rw` and for the regions of a token) and the stack region. Every access stays in it (byte by
byte), as `Step` enforces. (Unit U15a) The region of a constant-range capability (`Cap.constRange`:
no guard, a byte range whose base and length mention no variable, the way a global variable is
named) is also shared (`Spec.shared`, `Perm.sh`): its bytes take any value after every step, since
another task or an interrupt handler may write a global variable at any moment.

Exit (Q1–Q4), at the return address: sp, gp, tp, s0–s11 as on entry (`Spec.Done`); a valuation
extending the entry one on the `out` variables under which the `out` registers have their
types and the exit constraint holds; the borrowed capabilities, with their exit fields, and the
given ones valid and separated; every byte of a token or a given capability one of the bytes
of the `take` capabilities and borrowed tokens (the Pool).

Choices that the syntax leaves to a 32-bit reading:

* `int(e)` is `e` modulo 2^32; a capability's range lies in `[0, 2^32]`.
* A word field (`Field` without `byte`) is a 4-byte, 4-aligned word, read little-endian. The
  syntax fixes 8 bytes (`Typed.Field.width`) for RV64; the design defers the 32-bit reading
  (phase4-design.md, question 8), and this is the natural one. The first checker rejects fields.
* Tokens (`TokDef`) are over RV32 memory and regions. The first checker rejects tokens.
-/
namespace NoCompiler.RV32

/-- `w : int(e)`: the word is `e` modulo 2^32 (the proof's D1). -/
def HasInt (ι : Typed.Val) (w : Word) (e : Typed.IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ 32 = e.eval ι % 2 ^ 32

/-- The word of four bytes from `a`, little-endian. -/
def read32 (m : Word → Byte) (a : Word) : Word := BitVec.ofNat 32 (readLE m a 4)

/-- What an unsafe module says a token means: an invariant of the memory in its footprint,
    which depends only on the bytes of the footprint. -/
structure TokDef where
  inv : List Region → (Word → Byte) → Prop
  local_ : ∀ fp m m', (∀ x, (∃ r ∈ fp, r.mem x) → m x = m' x) → inv fp m → inv fp m'
  /-- The live allocation units, for the allocator's token (`heapTok`): a function of the
      token's footprint. -/
  unit : List Region → Region → Prop := fun _ _ => False

abbrev TokEnv := String → TokDef

/-- The footprint of each token, a logical value chosen with the valuation. -/
abbrev TokFp := String → List Region

/-- The region of a byte capability: `len` bytes from `base`. -/
def BytesCap.region (ι : Typed.Val) (b : Typed.BytesCap) : Region :=
  ⟨BitVec.ofInt 32 (b.base.eval ι), (b.len.eval ι).toNat⟩

namespace Cap

/-- (unit U15a) A constant-range capability: no guard, and a byte range whose base and length mention
    no variable. A signature names a global variable this way (`borrow 1082167332 ↦ bytes[4] ro`); its
    region is shared (`Sig.sharedRegions`). -/
def constRange (c : Typed.Cap) : Bool :=
  c.guard == .tt && match c.kind with
    | .bytes b => b.base.terms.isEmpty && b.len.terms.isEmpty
    | .token _ => false

/-- The regions of a capability's footprint; none when its guard fails. -/
def regions (ι : Typed.Val) (F : TokFp) (c : Typed.Cap) : List Region :=
  if c.guard.eval ι then
    match c.kind with
    | .bytes b => [BytesCap.region ι b]
    | .token t => F t
  else []

/-- `x` is in the footprint. -/
def fp (ι : Typed.Val) (F : TokFp) (c : Typed.Cap) (x : Word) : Prop :=
  ∃ r ∈ regions ι F c, r.mem x

/-- A field holds in memory `m` (D2): an aligned word inside the range that is `int(ty)`, or,
    for a byte field, a byte inside the range whose value is `ty`. -/
def Field.holds (ι : Typed.Val) (m : Word → Byte) (b : Typed.BytesCap) (f : Typed.Field) : Prop :=
  if f.byte then
    (f.off : Int) + 1 ≤ b.len.eval ι ∧
      ((m (BitVec.ofInt 32 (b.base.eval ι + f.off))).toNat : Int) = f.ty.eval ι
  else
    (f.off : Int) + 4 ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % 4 = 0 ∧
      HasInt ι (read32 m (BitVec.ofInt 32 (b.base.eval ι + f.off))) f.ty

/-- A capability is valid in memory `m` (D2): a byte range inside the address space with its
    fields holding, or a token whose invariant holds; anything when the guard fails. -/
def valid (T : TokEnv) (ι : Typed.Val) (F : TokFp) (m : Word → Byte) (c : Typed.Cap) : Prop :=
  c.guard.holds ι →
    match c.kind with
    | .bytes b =>
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 32 ∧
        (∀ f ∈ b.fields, Field.holds ι m b f) ∧
        (b.heap = true → (T Typed.heapTok).unit (F Typed.heapTok) (BytesCap.region ι b))
    | .token t => (T t).inv (F t) m

end Cap

/-- A list of capabilities is separated (D3): the footprint of each writable capability and
    token meets no other one's. -/
def Separated (ι : Typed.Val) (F : TokFp) (cs : List Typed.Cap) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → cs[i].exclusive = true →
    ∀ x, Cap.fp ι F cs[i] x → ¬ Cap.fp ι F cs[j] x

namespace Sig
variable (σ : Typed.Sig)

/-- Where returned tokens and given capabilities may come from: the `take` capabilities and
    the borrowed tokens, at entry (the proof's Pool, D4). -/
def pool (ι : Typed.Val) (F : TokFp) (x : Word) : Prop :=
  (∃ c ∈ σ.take, Cap.fp ι F c x) ∨
    (∃ b ∈ σ.borrow, (match b.cap.kind with | .token _ => true | .bytes _ => false) = true ∧
      Cap.fp ι F b.cap x)

def readRegions (ι : Typed.Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter (fun c => !c.exclusive)).flatMap (Cap.regions ι F)

def writeRegions (ι : Typed.Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter (·.exclusive)).flatMap (Cap.regions ι F)

/-- (unit U15a) The regions of the constant-range capabilities: the global variables the signature
    names, which other agents may write at any moment. -/
def sharedRegions (ι : Typed.Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter Cap.constRange).flatMap (Cap.regions ι F)

def RegsHave (ι : Typed.Val) (s : State) (rs : List (Reg × Typed.IExpr)) : Prop :=
  ∀ p ∈ rs, HasInt ι (s.reg p.1) p.2

/-- The entry conditions P2–P6 (P1 and 16 ∣ sp are `Entry`), and (unit U14a) no byte of a
    capability or of the stack region is in the peripheral window: a peripheral register is not
    memory a function holds. -/
def Pre (T : TokEnv) (ι : Typed.Val) (F : TokFp) (s : State) : Prop :=
  RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ σ.entryCaps, Cap.valid T ι F s.mem c) ∧ Separated ι F σ.entryCaps ∧
    (∀ c ∈ σ.entryCaps, ∀ x, Cap.fp ι F c x → ¬ (Spec.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (s.reg Reg.sp).toNat ∧
    (∀ c ∈ σ.entryCaps, ∀ x, Cap.fp ι F c x → ¬ ioMem x) ∧
    (∀ x, (Spec.stackRegion s σ.stack).mem x → ¬ ioMem x)

/-- The exit conditions Q2–Q4 (Q1 is `Spec.Done`'s `Preserved`), and Q5. -/
def Post (T : TokEnv) (ι : Typed.Val) (F : TokFp) (s : State) (s' : State) : Prop :=
  ∃ ι' : Typed.Val, ∃ F' : TokFp, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ σ.exitCaps, Cap.valid T ι' F' s'.mem c) ∧ Separated ι' F' σ.exitCaps ∧
    (∀ c ∈ σ.fresh, ∀ x, Cap.fp ι' F' c x → pool σ ι F x) ∧
    -- Q5: the allocator's units that miss the Pool and the stack survive
    (∀ r, (T Typed.heapTok).unit (F Typed.heapTok) r → (∀ x, r.mem x → ¬ pool σ ι F x ∧
      ¬ (Spec.stackRegion s σ.stack).mem x) → (T Typed.heapTok).unit (F' Typed.heapTok) r)

/-- The signature as a specification: the logical argument is the valuation of the
    parameters and the footprints of the entry tokens. -/
def spec (T : TokEnv) : Spec (Typed.Val × TokFp) where
  pre a s := Pre σ T a.1 a.2 s
  post a s s' := Post σ T a.1 a.2 s s'
  reads a _ := readRegions σ a.1 a.2
  writes a _ := writeRegions σ a.1 a.2
  stack := σ.stack
  shared a _ := sharedRegions σ a.1 a.2

end Sig

/-- ⟦σ⟧, total: the function at `entry`, with code region `D` in image `c`, meets its
    signature under the token meanings `T`. -/
def Meets (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) : Prop :=
  VerifiedImg c D entry (Sig.spec σ T)

/-- (unit U20a) ⟦σ⟧ with stops: as `Meets`, but a run may also end at the entry of one of
    `stops`, functions that never return to their caller (ABORT-1 in docs/isa/trust.md). With no
    stops it is `Meets` (`MeetsStop.nil_iff`, RV32/Stop.lean). -/
def MeetsStop (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig)
    (stops : List Word) : Prop :=
  VerifiedImgStop c D entry (Sig.spec σ T) stops

/-- (unit U23a) ⟦σ⟧ without termination: as `MeetsStop`, but a run need not end: every prefix of
    every run is safe, and a run that leaves the code returns as `Meets` says or is at the entry of
    one of `stops`. `Meets` and `MeetsStop` each give it (`Meets.toP`, `MeetsStop.toP`,
    RV32/Partial.lean). -/
def MeetsP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig)
    (stops : List Word) : Prop :=
  VerifiedImgP c D entry (Sig.spec σ T) stops

end NoCompiler.RV32
