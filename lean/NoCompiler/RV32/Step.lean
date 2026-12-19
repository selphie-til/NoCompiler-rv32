import NoCompiler.RV32.Machine

/-
Two step relations, as NoCompiler/Step.lean has for RV64.

`HwStep` is the machine: fetch the instruction at pc from memory (one parcel, or
two for a 32-bit instruction), execute it.

`Step c P` is what a proof steps through. It differs from `HwStep` in three ways. Two make it
smaller:

* the instruction comes from the code image `c`, not from memory;
* every load and store has to lie in the permission `P`;

and one makes it larger:

* when an instruction changes sp, every byte of the stack region that the change moves from not
  below sp to below it (`Perm.lost`), or from below sp to not below it (`Perm.gained`), may hold any
  value afterwards (`Perm.Havoc`). An interrupt handler writes below the sp of the task it
  interrupts (docs/isa/trust.md, "Accesses below sp"); a byte below sp cannot be read, so the
  writes it may have made are all covered by letting the byte take any value when it goes below sp
  and when it comes back from below;
* an instruction whose result has sp outside `[base, top]` of the stack region (`top` is the entry sp,
  `Perm.spOk`) is not a step: the run is stuck there;
* (unit U14a) a load may also read a word of the peripheral window (`ioMem`) and a store may write one
  outside the blocks of `ioDeny`, with `lw` and `sw` only; after every step every byte of the window may
  hold any value (`Perm.Havoc`). A peripheral register changes between instructions (a counter, a status
  bit, the effect of a write), so a read returns an arbitrary word, two reads of one register may differ,
  and nothing a store writes there is read back;
* (unit U15a) after every step every byte of the shared regions of the permission (`Perm.sh`: the
  constant ranges a signature names, the global variables) may hold any value (`Perm.Havoc`). Another
  task or an interrupt handler may write a global variable between any two instructions, so a read of
  one returns an arbitrary value, two reads may differ, and what a store wrote may be gone;
* (unit U19a) a CSR instruction has to access only the CSRs of two tables: it may read a CSR of
  `csrRead` and write one of `csrWrite` (`InstrOk`). After every step every CSR may hold any value:
  `Perm.Havoc` says nothing of `State.csr`. A CSR changes between instructions (a counter counts, an
  interrupt handler writes `mepc` and `mcause`, the hardware sets status bits), so a read returns an
  arbitrary word, two reads may differ, and what a write left is not read back.

`HwIoStep` is the machine with its peripherals: a `HwStep`, after which the window may hold anything.
`HwEnvStep sh` is the machine with its peripherals and the other agents that write the regions `sh`: a
`HwStep`, after which the window and the bytes of `sh` may hold anything. (unit U19a) Neither says
anything of `State.csr` either, so after each of their steps every CSR may hold any value; `HwStep`
itself is deterministic and keeps a CSR's value as `exec` leaves it.

`HwStep`'s result is always one of the results `Step` allows when `Step` allows the instruction at
all (`HwStep.toStep`).

The program logic over `Step` (`Reach`, `Exec`) is NoCompiler/Core/Reach.lean.

Part of the trusted base.
-/
namespace NoCompiler.RV32

/-! ## Regions and permissions -/

/-- `size` bytes from `base`, wrapping at 2^32. -/
structure Region where
  base : Word
  size : Nat

namespace Region
def mem (r : Region) (x : Word) : Prop := (x - r.base).toNat < r.size
/-- The `n` bytes from `a` all lie in `r`. -/
def covers (r : Region) (a : Word) (n : Nat) : Prop := (a - r.base).toNat + n ≤ r.size
end Region

/-! ## The peripheral window (unit U14a) -/

/-- The peripheral registers of the ESP32-C61: `0x60000000` to `0x600CFFFF` (TRM v1.0, table 5.3-1).
    The same for every function (docs/rv32/u14-periph-design.md, option (a)). -/
def ioWindow : Region := ⟨0x60000000, 0xD0000⟩

/-- The ranges of the window no run may write (docs/rv32/u14-periph-design.md, question 3 (iii);
    docs/rv32/u18-loaded-ptr-design.md, unit U18c): the blocks that fetch instructions or start DMA, and
    those of access permissions, interrupts, the watchdog and bus or memory monitoring. A block runs from
    its base in ESP-IDF v6.1.1 `soc/esp32c61/register/soc/reg_base.h` to the next base there (CACHE to the
    end of the window), so it covers any unnamed addresses after it, except where the list below says
    otherwise:
    * PSARM_MEM_MONITOR is not in `reg_base.h`; it is the 4 KB of TRM v1.0 table 5.3-2;
    * CPU_APM runs from its base to MODEM_SYSCON (`soc/esp32c61/include/modem/reg_base.h`); from there to
      PMU's base every byte is denied except four ranges of clock registers (24 bytes), which a store
      may write: MODEM_SYSCON + `0x4` (CLK_CONF) and + `0x14` (CLK_CONF1), MODEM_LPCON + `0x4` to + `0xF`
      (the low-power clock selects) and + `0x18` (CLK_CONF). Each denied range there is named by its first
      register, and I2C_ANA_MST (`0x600AF800`) runs to PMU;
    * (unit U21a, docs/rv32/u21-periph-rest-design.md) four more words a store may write, each cut out
      of its block: MSPI0 + `0x344` (XTS_DESTINATION), + `0x354` (XTS_DESTROY) and + `0x38C`
      (XTS_PSEUDO_ROUND_CONF), the manual-encryption registers of XTS_AES; INTPRI + `0x90`
      (CPU_INTR_FROM_CPU_0), which raises the cross-core software interrupt (assumption IO-4 of
      docs/isa/trust.md); CACHE + `0x16C` (L1_CACHE_ACS_FAIL_INT_CLR), which clears the cache access
      error interrupt. A denied range after an open word is named by its first register
      (`spi_mem_c_reg.h`, `intpri_reg.h`, `cache_reg.h`); MSPI0 + `0x390` to + `0x3EF` has no register,
      so the last MSPI0 range is named by the first one after it, REGISTERRND_ECO_HIGH (+ `0x3F0`). -/
def ioDeny : List Region :=
  [ ⟨0x60002000, 0x344⟩     -- MSPI0
  , ⟨0x60002348, 0xC⟩       -- MSPI0_XTS_PHYSICAL_ADDRESS
  , ⟨0x60002358, 0x34⟩      -- MSPI0_XTS_STATE
  , ⟨0x60002390, 0xC70⟩     -- MSPI0_REGISTERRND_ECO_HIGH
  , ⟨0x60003000, 0x1000⟩    -- MSPI1
  , ⟨0x60010000, 0x3000⟩    -- INTMTX
  , ⟨0x6001A000, 0x1000⟩    -- PSARM_MEM_MONITOR
  , ⟨0x60080000, 0x1000⟩    -- AHB_DMA
  , ⟨0x60081000, 0x8000⟩    -- SPI2
  , ⟨0x60092000, 0x1000⟩    -- MEM_MONITOR
  , ⟨0x60093000, 0x2000⟩    -- PAU
  , ⟨0x60098000, 0x1000⟩    -- TEE
  , ⟨0x60099000, 0x1000⟩    -- HP_APM
  , ⟨0x6009A000, 0xFC00⟩    -- CPU_APM
  , ⟨0x600A9C00, 0x4⟩       -- MODEM_SYSCON
  , ⟨0x600A9C08, 0xC⟩       -- MODEM_SYSCON_CLK_CONF_FORCE_ON
  , ⟨0x600A9C18, 0x53E8⟩    -- MODEM_SYSCON_WIFI_BB_CFG
  , ⟨0x600AF000, 0x4⟩       -- MODEM_LPCON
  , ⟨0x600AF010, 0x8⟩       -- MODEM_LPCON_MODEM_SRC_CLK_CONF
  , ⟨0x600AF01C, 0x7E4⟩     -- MODEM_LPCON_CLK_CONF_FORCE_ON
  , ⟨0x600AF800, 0x800⟩     -- I2C_ANA_MST
  , ⟨0x600B1C00, 0xC00⟩     -- LP_WDT
  , ⟨0x600B3400, 0x400⟩     -- LP_TEE
  , ⟨0x600B3800, 0x800⟩     -- LP_APM
  , ⟨0x600C2000, 0x3000⟩    -- BUS_MONITOR
  , ⟨0x600C5000, 0x90⟩      -- INTPRI
  , ⟨0x600C5094, 0x2F6C⟩    -- INTPRI_CPU_INTR_FROM_CPU_1
  , ⟨0x600C8000, 0x16C⟩     -- CACHE
  , ⟨0x600C8170, 0x7E90⟩ ]  -- CACHE_L1_CACHE_ACS_FAIL_INT_RAW

/-- The byte at `x` is a byte of the peripheral window. -/
def ioMem (x : Word) : Prop := ioWindow.mem x

/-- The byte at `x` is a byte of the window a store may write: in no block of `ioDeny`. -/
def ioWritable (x : Word) : Prop := ioMem x ∧ ∀ r ∈ ioDeny, ¬ r.mem x

namespace Reg
abbrev zero : Reg := 0
abbrev ra : Reg := 1
abbrev sp : Reg := 2
abbrev gp : Reg := 3
abbrev tp : Reg := 4
end Reg

/-- What a run may touch.

The stack region `stk` is its own field, apart from `wr`. A byte of it may be read or written only
while it is not below the stack pointer: an interrupt handler saves registers below the sp of the
task it interrupts, so a byte below sp can change at any moment (docs/isa/trust.md). The other
regions are not tied to sp. -/
structure Perm where
  /-- Readable only. -/
  rd : List Region
  /-- Readable and writable. -/
  wr : List Region
  /-- The function's stack region: readable and writable at and above the current sp. -/
  stk : Region
  /-- (unit U15a) The shared regions: bytes that other agents (another task, an interrupt handler)
      may write at any moment. Each step may leave any value in them (`Perm.Havoc`); they give no
      access by themselves (`InstrOk` reads `rd`, `wr` and `stk` only). -/
  sh : List Region := []

namespace Perm
/-- The byte at `x` is in the stack region and not below `sp`. -/
def stackAt (P : Perm) (sp x : Word) : Prop := P.stk.mem x ∧ sp.toNat ≤ x.toNat

/-- (unit U15a) The byte at `x` is in a shared region. -/
def shMem (P : Perm) (x : Word) : Prop := ∃ r ∈ P.sh, r.mem x

/-- The bytes of the stack region that an sp change from `sp` to `sp'` puts below the stack pointer:
    in the region, not below `sp`, below `sp'`. Words are compared as numbers, as in `stackAt`, so
    an sp change that does not raise sp (or wraps around) loses nothing. -/
def lost (P : Perm) (sp sp' x : Word) : Prop := P.stackAt sp x ∧ ¬ P.stackAt sp' x

/-- The bytes of the stack region that an sp change from `sp` to `sp'` brings from below the stack
    pointer to not below it: in the region, below `sp`, not below `sp'`. They were below sp while an
    interrupt may have written them. As for `lost`, an sp change that does not lower sp loses
    nothing. -/
def gained (P : Perm) (sp sp' x : Word) : Prop := ¬ P.stackAt sp x ∧ P.stackAt sp' x

/-- The top of the stack region, `base + size`: the entry sp for a region made by `Spec.stackRegion`,
    whatever the size (the wrap-around of `sp - n` cancels). -/
def top (P : Perm) : Word := P.stk.base + BitVec.ofNat 32 P.stk.size

/-- `sp` lies in `[base, top]` of the stack region, compared as numbers, as `stackAt` compares: not
    above the entry sp and not below the bottom of the region. An sp that wraps around below 0 is a
    large number, above the top, and an sp that wraps past 2^32 to a small number is below the base
    (for a region that does not wrap, which `Sig.Pre` gives), so neither is a step; sp equal to the
    entry sp is allowed, `stack 0` included. -/
def spOk (P : Perm) (sp : Word) : Prop := P.stk.base.toNat ≤ sp.toNat ∧ sp.toNat ≤ P.top.toNat

/-- The byte at `x` may be read when the stack pointer is `sp`. -/
def readableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.rd ++ P.wr, r.mem x) ∨ P.stackAt sp x
/-- The byte at `x` may be written when the stack pointer is `sp`. -/
def writableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stackAt sp x

/-- The byte at `x` may change in a run for some value of the stack pointer: the bytes `P` could ever
    let a run write, every byte of the peripheral window, which changes on its own (the blocks of
    `ioDeny` too), and (unit U15a) every byte of a shared region, which other agents write.
    `Protected` and the memory frame read this, so they do not depend on a state. -/
def writable (P : Perm) (x : Word) : Prop :=
  (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x ∨ ioMem x ∨ P.shMem x

/-- Every byte of the `n` bytes from `a` may be read when the stack pointer is `sp`; the bytes need
    not lie in one region. -/
def canRead (P : Perm) (sp a : Word) (n : Nat) : Prop :=
  ∀ i, i < n → P.readableAt sp (a + BitVec.ofNat 32 i)
/-- Every byte of the `n` bytes from `a` may be written when the stack pointer is `sp`. -/
def canWrite (P : Perm) (sp a : Word) (n : Nat) : Prop :=
  ∀ i, i < n → P.writableAt sp (a + BitVec.ofNat 32 i)

theorem writable_of_at {P : Perm} {sp x : Word} (h : P.writableAt sp x) : P.writable x :=
  h.elim Or.inl fun h => Or.inr (Or.inl h.1)
end Perm

/-! ## The CSRs a run may access (unit U19a) -/

/-- The CSRs an instruction may read (docs/rv32/u19-zicsr-design.md, question 4 (a)): those the
    functions in view read, each readable on the ESP32-C61 (TRM v1.0, section 2.5.1) without a side
    effect. `cycle` (`0xC00`, the read-only shadow of `mcycle`), `mhartid` (`0xF14`), `mstatus`
    (`0x300`), `mtvec` (`0x305`), and the CLIC CSRs `mintthresh` (`0x347`) and `mintstatus`
    (`0xFB1`). (Unit U23c, docs/rv32/u23-may-loop-design.md question 8 (c1)) `mcycle` (`0xB00`), the
    machine cycle counter that `cycle` shadows, which the ROM's `ets_delay_us` reads to wait (TRM
    v1.0, register 2.37; reading it has no side effect). `mnxti` (`0x345`), whose read claims an
    interrupt, and `mscratchcsw` and `mscratchcswl` (`0x348`, `0x349`) are not here. -/
def csrRead : List (BitVec 12) := [0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1, 0xB00]

/-- The CSRs an instruction may write (docs/rv32/u19-zicsr-design.md, question 3 (a)): `mintthresh`
    (`0x347`), the CLIC interrupt threshold, with any value, raised or lowered. It changes which
    interrupts may interrupt, not which handler runs or where the run goes; the theorems already let
    an interrupt come between any two instructions (docs/isa/trust.md, CSR-3). -/
def csrWrite : List (BitVec 12) := [0x347]

/-- What an instruction at state `s` needs from the permission: the accesses lie in it for the sp of
    `s`, the state before the instruction, or (unit U14a) the access is a word (`lw`, `sw`: width 4) of
    the peripheral window, outside the blocks of `ioDeny` for a store. `exec` has no result for a
    misaligned access, so a word of the window that a step reads or writes is 4-aligned. (unit U19a)
    A CSR instruction that reads its CSR (`CsrOp.reads`) needs it in `csrRead`, and one that writes
    it (`CsrOp.writes`) needs it in `csrWrite`; the encoding decides both, not the values. -/
def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ ∀ i, i < 4 → ioMem (ea s rs1 off + BitVec.ofNat 32 i))
  | .store op rs1 _ off, s => P.canWrite (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ ∀ i, i < 4 → ioWritable (ea s rs1 off + BitVec.ofNat 32 i))
  | .csr op rd src c, _ => (op.reads rd = true → c ∈ csrRead) ∧ (op.writes src = true → c ∈ csrWrite)
  | _, _ => True

/-! ## The code image -/

/-- A run of consecutive 16-bit parcels from `base`: one piece of the code image. -/
structure Seg where
  base : Word
  halves : Array Half

namespace Seg
/-- The instruction that starts at `pc` in this segment: `none` outside it, at an odd offset,
    where the parcels do not decode, or where a 32-bit instruction would run past its end (the
    second parcel is the next one of this segment, never one of another). -/
def fetch (g : Seg) (pc : Word) : Option Decoded :=
  let off := (pc - g.base).toNat
  if off % 2 = 0 then
    g.halves[off / 2]?.bind fun lo => decodeAt lo g.halves[off / 2 + 1]?
  else none

/-- `x` is one of the segment's bytes. -/
def mem (g : Seg) (x : Word) : Prop := (x - g.base).toNat < 2 * g.halves.size

/-- Memory holds the segment: what the loader establishes before the first instruction runs. -/
def Loaded (g : Seg) (m : Word → Byte) : Prop :=
  ∀ i (h : i < g.halves.size), read16 m (g.base + BitVec.ofNat 32 (2 * i)) = g.halves[i]
end Seg

/-- The code image: a list of segments. The segments need not be disjoint or sorted: `fetch` takes
    the first segment that has an instruction at `pc`, and every segment has to be loaded, so
    two segments that overlap and disagree make `Loaded` false (a premise nothing satisfies), never
    a wrong fetch. A function in flash and a callee in IRAM are two segments; the image does not
    cover the memory between them. -/
structure Code where
  segs : List Seg

namespace Code
/-- The instruction that starts at `pc`: that of the first segment that has one. -/
def fetch (c : Code) (pc : Word) : Option Decoded := c.segs.findSome? fun g => g.fetch pc

/-- `x` is a byte of one of the segments. -/
def mem (c : Code) (x : Word) : Prop := ∃ g ∈ c.segs, g.mem x

/-- Memory holds every segment. -/
def Loaded (c : Code) (m : Word → Byte) : Prop := ∀ g ∈ c.segs, g.Loaded m
end Code

/-! ## Step relations -/

/-- The instruction the machine fetches at `pc`. The second parcel only matters for a
    32-bit instruction. -/
def fetchMem (m : Word → Byte) (pc : Word) : Option Decoded :=
  decodeAt (read16 m pc) (some (read16 m (pc + 2)))

/-- `s'` is `s₁`, the state `s` steps to, except that the bytes of the stack region that this step
    moved across the stack pointer, in either direction (`Perm.lost` and `Perm.gained`, for the sp of
    `s` and the sp of `s₁`), every byte of the peripheral window (`ioMem`, unit U14a) and every byte of a
    shared region (`Perm.shMem`, unit U15a) may hold any value. The registers and the pc are `s₁`'s;
    (unit U19a) nothing is said of the CSRs, so every CSR of `s'` may hold any value. -/
structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) x →
    ¬ ioMem x → ¬ P.shMem x → s'.mem x = s₁.mem x

/-- The machine. It is deterministic: (unit U19a) a CSR keeps the value `exec` leaves in it. -/
inductive HwStep : State → State → Prop
  | exec {s s' : State} {d : Decoded} :
      aligned s.pc 2 → fetchMem s.mem s.pc = some d → exec d.instr d.len s = some s' → HwStep s s'

/-- The machine with its peripherals (unit U14a): a machine step to `s₁`, after which every byte of
    the peripheral window may hold any value. The registers, the pc and the bytes outside the window are
    `s₁`'s. -/
inductive HwIoStep : State → State → Prop
  | step {s s₁ s' : State} :
      HwStep s s₁ → s'.regs = s₁.regs → s'.pc = s₁.pc → (∀ x, ¬ ioMem x → s'.mem x = s₁.mem x) →
      HwIoStep s s'

/-- The machine with its peripherals and the agents that write the regions `sh` (unit U15a): a machine
    step to `s₁`, after which every byte of the peripheral window and of a region of `sh` may hold any
    value. The registers, the pc and the other bytes are `s₁`'s. Another task or an interrupt handler
    that writes a global variable between two instructions is such a step. -/
inductive HwEnvStep (sh : List Region) : State → State → Prop
  | step {s s₁ s' : State} :
      HwStep s s₁ → s'.regs = s₁.regs → s'.pc = s₁.pc →
      (∀ x, ¬ ioMem x → (¬ ∃ r ∈ sh, r.mem x) → s'.mem x = s₁.mem x) → HwEnvStep sh s s'

/-- What proofs step through: instructions from the image, accesses within `P` or the peripheral
    window, the sp after the instruction not above the top of the stack region (`Perm.spOk`), and the
    bytes of the stack region that the instruction moves across the stack pointer, the bytes of the
    window and the bytes of the shared regions take any value (`Perm.Havoc`). `s'` is the result of
    `exec` (`s₁`) outside the window and the shared regions when no byte moves, which is every
    instruction that does not change sp. -/
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.spOk (s₁.reg Reg.sp) → P.Havoc s s₁ s' → Step c P s s'

namespace Perm
variable {P : Perm} {s s₁ s' : State}

/-- The no-havoc choice: `s₁` itself. -/
theorem Havoc.refl (P : Perm) (s s₁ : State) : P.Havoc s s₁ s₁ := ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩

/-- A step that leaves sp as it was moves no byte of the stack region, so the result is `s₁` outside
    the peripheral window and the shared regions. -/
theorem Havoc.mem_of_sp (h : P.Havoc s s₁ s') (hsp : s₁.reg Reg.sp = s.reg Reg.sp) :
    ∀ x, ¬ ioMem x → ¬ P.shMem x → s'.mem x = s₁.mem x := fun x =>
  h.mem x (fun hl => hl.2 (by rw [hsp]; exact hl.1)) (fun hg => hg.1 (by rw [← hsp]; exact hg.2))

end Perm

/-- A `Step` from a state whose instruction is `d` is `exec`'s result, whose sp is not above the top
    of the stack region, with the moved bytes havoced. -/
theorem Step.inv {c : Code} {P : Perm} {s s' : State} {d : Decoded} (hf : c.fetch s.pc = some d)
    (h : Step c P s s') :
    ∃ s₁, NoCompiler.RV32.exec d.instr d.len s = some s₁ ∧ P.spOk (s₁.reg Reg.sp) ∧
      P.Havoc s s₁ s' := by
  cases h with
  | exec hf' _ hx hsp hh => rw [hf] at hf'; cases hf'; exact ⟨_, hx, hsp, hh⟩

/-! ## The image and memory agree -/

/-- A second parcel that is only there in memory does not change what was decoded. -/
theorem decodeAt_some {lo : Half} {hi : Option Half} {d : Decoded} (x : Half)
    (h : decodeAt lo hi = some d) (hx : ∀ y, hi = some y → y = x) : decodeAt lo (some x) = some d := by
  unfold decodeAt at h ⊢
  split
  · rwa [ite_eq_left ‹_›] at h
  · rw [ite_eq_right ‹_›] at h
    split
    · rwa [ite_eq_left ‹_›] at h
    · rw [ite_eq_right ‹_›] at h
      cases hi with
      | none => cases h
      | some y => rw [hx y rfl] at h; exact h

/-- With the segment loaded, the machine fetches what the segment says. -/
theorem Seg.fetchMem_eq {g : Seg} {m : Word → Byte} (hl : g.Loaded m) {pc : Word} {d : Decoded}
    (h : g.fetch pc = some d) : fetchMem m pc = some d := by
  unfold Seg.fetch at h
  dsimp only at h
  split at h
  · rename_i heven
    cases hlo : g.halves[(pc - g.base).toNat / 2]? with
    | none => rw [hlo] at h; cases h
    | some lo =>
      rw [hlo] at h
      obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.1 hlo
      have hpc : g.base + BitVec.ofNat 32 (2 * ((pc - g.base).toNat / 2)) = pc := by
        have e : 2 * ((pc - g.base).toNat / 2) = (pc - g.base).toNat := by omega
        rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      have h0 : read16 m pc = lo := by rw [← hget, ← hl _ hlt, hpc]
      unfold fetchMem
      rw [h0]
      refine decodeAt_some _ h (fun y hy => ?_)
      obtain ⟨hlt1, hget1⟩ := Array.getElem?_eq_some_iff.1 hy
      have hpc1 : g.base + BitVec.ofNat 32 (2 * ((pc - g.base).toNat / 2 + 1)) = pc + 2 := by
        rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, hpc]
        rfl
      rw [← hget1, ← hl _ hlt1, hpc1]
  · cases h

/-- With the image loaded, the machine fetches what the image says. -/
theorem Code.fetchMem_eq {c : Code} {m : Word → Byte} (hl : c.Loaded m) {pc : Word} {d : Decoded}
    (h : c.fetch pc = some d) : fetchMem m pc = some d := by
  obtain ⟨g, hg, hf⟩ := List.exists_of_findSome?_eq_some h
  exact Seg.fetchMem_eq (hl g hg) hf

end NoCompiler.RV32
