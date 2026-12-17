# What a result depends on

An RV64 function guarantee uses `VerifiedImg` (total) or `VerifiedImgP` (partial) for its signature’s meaning ⟦σ⟧
([spec.md](spec.md)). What it trusts depends on where it comes from, which the ledger records:

| Source | Trusts |
| --- | --- |
| **Checked** by the Rust checker | the checker's implementation and rules, plus any assumed contracts or lemmas |
| **Proved** with Lean | the trusted base below; inspect the theorem, its hypotheses and its axioms. Relational results may cover only finished runs; native proof paths also trust Lean's compiled evaluation ([cli.md](../typed/cli.md)) |
| **Proved by hand** in Lean | the trusted base below |
| **Assumed** (unsafe contract) | nothing is checked; every caller's guarantee is conditional on it |

## Trusted (RISC-V)

| What | Where | How it is checked |
| --- | --- | --- |
| Lean 4 kernel | `lean/lean-toolchain` | Kernel-only proofs admit `propext`, `Classical.choice`, `Quot.sound`; the proof drivers check `#print axioms`. Native relational paths may admit compiled-evaluation axioms. |
| Instruction decoding | `lean/NoCompiler/Isa.lean` | `decode_encode` (proved); a Rust mirror compared with llvm-mc over a word sweep (`crates/nocompiler-rv/tests/decode.rs`) and with the Lean decoder (`tests/semantics.rs`). |
| Instruction semantics | `lean/NoCompiler/Machine.lean` | Tested, not proved: random programs on the Lean semantics, qemu-riscv64 and the Sail emulator (`tests/semantics.rs`, `tests/sail.rs`). |
| The machine step `HwStep` | `lean/NoCompiler/Step.lean` | By reading: fetch, decode, execute, or hand `ecall` to the environment. |
| The environment model | `lean/NoCompiler/Env.lean` | By reading; assumptions in [environment.md](environment.md). |
| Result definitions | `Reach`, `Exec`, `ReachP`, `ExecP`, `Perm`, `Spec`, `Entry`, `VerifiedImg`, `VerifiedImgP`, `Preserved` | By reading [spec.md](spec.md). |
| The meaning of a signature | `lean/NoCompiler/Typed/Lang.lean`, `Typed/Sem.lean` (`Meets`), `Typed/SemPartial.lean` (`MeetsP`) | By reading against the design note and D1–D5 of the soundness proof. |
| Token definitions | `TokDef` values of an unsafe module | By reading: each is a claim about what the token's memory holds. |
| Assumed contracts | the ledger | Each is a hypothesis of every result depending on it. |
| The Rust checker, for checker-only results | `crates/nocompiler-typed` | Unit tests (the Presburger procedure against brute force), the corpus `tests/typed/corpus/`, `tests/object.rs`, and `tests/exec.rs` (accepted functions run on a permission-enforcing interpreter). |
| Linked ROM memset prefix (U141) | At 0x4003678e only, Lean matches the 168 bytes, decodes the real instruction starts and checks two typing contexts for the twelve stores and return. The high parcel bit adds 2^32 bytes modulo the RV32 PC. | The physical domain remains 168 bytes. The internal call and return require exact register values. Ordinary register and return checks cover saving and restoring the outer link. [Contract and limits](../rv32/u141.md). |
| Unreachable zero padding (U139) | `Fn.starts` skips a failed fetch only for an actual aligned `0x0000` parcel in the image. `pointsOk` excludes that position from the type map. | The entry and each live successor require a type. Jumping or falling through into the gap fails. The image and code domain retain the bytes. No new instruction semantics. [Example and limits](../rv32/u139.md). |
| The bytes the theorem is about | `def code` in the module, built by `nocompiler-rv/src/rv32_elf.rs` (`function`) and `Code.lean()` from the symbol's address and size in the ELF; since U9a it is an image of one segment, `{ segs := [{ base, halves }] }` | By reading and by tests: the listing of the three functions of the ESP32-C61 fixture equals GNU objdump's (`crates/nocompiler-cli/tests/rv32.rs`, `tests/rv32/fixtures/esp32c61.txt`), objects built by clang equal llvm-objdump's. The theorem is about the parcels of the symbol as the ELF gives them: a wrong symbol size or a function that continues past its symbol is a wrong theorem, not a failed check. The Rust text audit (`rv32::lean::audit`) is not part of the proof. |
| The signature and the code region | `fn.sig` and `fn.dom` in the module. The region is `[(fn.origin, 2 * fn.size)]` except for fixed ROM frames, including the [U27 USB function](../rv32/u27-rom-frame.md), [U31 UART functions](../rv32/u31-rom-uart.md), [U33 receivers and U35 channel switch and flush](../rv32/u32-u36-rom.md) and [U90–95 UART bodies](../rv32/u90-u95.md), whose body, save and restore fragments occupy three separate ranges per function. For a U57 tail component, `origin` is the beginning of the entire component and `entry` selects one of its members. | The Rust `.ann` reader (`rv32/ann.rs`, `infer.rs`) supplies the signature. The kernel checks that the function meets *that* signature. Read `sig` in the module (`--log-dir` keeps it). A wrong annotation is rejected or proves a statement the reader did not intend. It cannot prove the intended statement falsely. |
| The image is in memory and nothing writable overlaps it | `Code.Loaded`, `Protected` | Hypotheses of `VerifiedImg.hw`. |
| The hardware implements RV64IM + Zba + Zbb | | Outside nocompiler. |

## Trusted (AArch64)

An AArch64 result is `A64.Meets`, `MeetsFP` for a `partial` function (every prefix of every run
is safe), or `MeetsFA` for a function with calls, from `Prog.check_sound`
(`lean/NoCompiler/A64/Sound/Prog.lean`) under the hypothesis that external callees meet their
signatures.

| What | Where | How it is checked |
| --- | --- | --- |
| Lean 4 kernel | as above | as above |
| Decoding and semantics | `lean/Arm64/Trusted/ISA/*.lean`: six files of google-deepmind/code-verification, vendored unmodified (`scripts/arm64/check-vendor.sh`) | Upstream's decode/encode proof and differential tests against LLVM, Unicorn and Sail (not re-run here). |
| The extension layer (dot product) | `lean/NoCompiler/A64/Ext/` | By reading against the Arm ARM; tested against QEMU and LLVM ([a64-extensions.md](a64-extensions.md)). |
| The step relation | `lean/NoCompiler/A64/Machine.lean` (`Step`, `InstrOk`, `access`, `Step.ext`) | By reading: the instruction comes from the image, its accesses lie in the permission, only listed instructions step, a faulting step is not a step. SIMD/FP data processing is `pure` (lemmas `*_mem` in `Sound/SimdStep.lean`). |
| The machine of the adequacy theorems | `lean/NoCompiler/A64/Adequacy.lean` (`HwStepUp`, `HwStep`, `Code.LoadedA`) | `HwStepUp` is upstream's `Arm64.Step` without hooks; `scripts/arm64/upstream-step/check.sh` proves them equal against a pinned upstream. |
| Result definitions | `Core/Reach.lean`, `A64/Spec.lean`, `A64/Sem.lean`, `Lib.Ok` | By reading. |
| External callees meet their signatures | `hE : Lib.Ok code T ext` | An assumption. Each domain is the callee's ELF symbol range; no theorem is written for a caller of an external with unknown size. |
| The meaning of a signature | `A64/Sem.lean` with `Typed/Lang.lean`, `Typed/Sem.lean` | By reading. |
| Memory is mapped with the needed permission | `Mapped` | Assumption about the loader and caller. |
| Nothing writable lies in the code image (W^X) | `Protected` | Assumption about the loader and caller. |
| The system-call model | `A64/Env.lean`, `Step.svc` | By reading against the Linux AArch64 ABI ([environment.md](environment.md)); the adequacy theorems assume the kernel keeps to it (`HandlerOk`). |
| The environment | assumed | One thread, no signal handlers, no other writer of held memory, no MMIO. Linux AAPCS64: x16, x17, x18, x30 and the flags are not preserved, so results say nothing about x18 as a platform register. |

The soundness of the AArch64 checker (`A64.Fn.check_sound`) and the adequacy theorems
(`Exec.hw_safe`, `hw_final`, `hw_terminates`, `VerifiedImg.hw`) are proved. Checker-only AArch64
verdicts trust `crates/nocompiler-typed/src/a64`.

## Trusted (RV32)

The RV32IMC model for the ESP32-C61 (`lean/NoCompiler/RV32/`, [phase0.md](../rv32/phase0.md)).

A `proved` result is `nocompiler safe prove ELF --function SYM --ann FILE.ann` for one function of an ELF32 image, or for a closed set of functions given together ("A closed set of functions" below; [cli.md](../typed/cli.md)). For one function that calls nothing it is two Lean theorems about the same `code`, `fn` and `fn.sig`, bundled in one:

```lean
theorem meets (T : NoCompiler.RV32.TokEnv) :
    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig := fn.check_sound code T chk

theorem pre_sat (T : NoCompiler.RV32.TokEnv) :
    ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),
      NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧
        (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧
        NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=
  fn.pre_sat code T chk wit (by decide +kernel)

theorem proved (T : NoCompiler.RV32.TokEnv) : Meets ... ∧ ∃ a s, Entry ... ∧ pre ∧ Protected ... := ⟨meets T, pre_sat T⟩
```

where `code` is the function's parcels as the ELF holds them, `chk : fn.check code = true` is decided by `decide +kernel`, and `fn.sig` is the signature printed in the module. `meets` quantifies over the entry states with the precondition; `pre_sat` says that there is one: some state is an entry state of the function (`Entry`: `pc` at the entry, `ra` 2-aligned and outside the code, `sp` 16-aligned) with `Sig.spec fn.sig T`'s precondition, and the permission of that run is `Protected` on the code (no byte it may write is a code byte), for every meaning `T` of tokens (the profile has no tokens, so `T` does not occur in the witness). So `meets` is never vacuous: an `.ann` whose `where` clause cannot hold (for example `0 < 0`, which used to give `proved`) is refused. `pre_sat` follows from `Fn.pre_sat` (`RV32/Sound/Sat.lean`) and a witness `wit`, a valuation of the parameters, an `sp`, an `ra` and (unit U18b) the words of memory that word fields read, which `safe prove` finds (`crates/nocompiler-typed/src/rv32/witness.rs`: the Presburger procedure answers satisfiability and the values are fixed one at a time) and the kernel checks: `decide +kernel` evaluates `Fn.satOk wit`, which tests the `in` registers, the entry constraint, every borrowed range in the address space and clear of the stack region, the stack below `sp`, `sp` 16-aligned, `ra` 2-aligned and outside the code, every segment of the code image inside the address space, the borrowed ranges pairwise apart where one of them is read-write (`Separated`, a hypothesis of `Sig.Pre` that the exit state must also meet), and every read-write range and the stack region clear of every segment of the code image (`Protected`), and (unit U14a) every borrowed range, the stack region and every segment of the code image clear of the peripheral window `0x60000000..0x600CFFFF` (the window conjunct of `Sig.Pre`; for the segments, `Protected`, since the window's bytes count as writable), and (unit U15a) every read-only constant range clear of every segment too (`Protected`, since the bytes of a constant range count as writable; "Global variables" below), and (unit U18a) each word field holding in the witness's memory (the words of `wit`, each written as 4 bytes little-endian, every other byte 0) and every range with fields clear of every segment (the precondition then reads memory, and a field whose value differed from the code bytes under it would hold in no state that also holds the code; "Word fields" below). The witness is not trusted; a wrong one makes Lean fail. When Rust finds none, `safe prove` prints `REJECTED [sig] the precondition has no satisfying assignment found` and does not run Lean. The command checks the module in the Lean kernel and reads the axioms of `proved` with `Lean.collectAxioms` (it uses `meets` and `pre_sat`): `proved` needs a subset of `propext`, `Classical.choice` and `Quot.sound`, a module text with exactly the theorems `chk`, `meets`, `pre_sat` and `proved` as the generator writes them, and no `sorry`, `native_decide` or new `axiom`. `checked` (the Rust checker alone, `safe check`) is not a proof and is a different word on purpose; it does not look for a witness, so it still says `checked` for an `.ann` that `safe prove` refuses.

What is proved, with no trust in a reader: `Fn.check_sound` (`RV32/Sound/`: the checker's acceptance implies `Meets`, including termination by `Core.Rank`; since unit U23b `Fn.check_soundP`, acceptance implies `MeetsP`, without termination, for a `partial` function), the adequacy theorems (`RV32/Adequacy.lean`: `Exec.hw_safe`, `hw_final`, `hw_terminates`, `VerifiedImg.hw`, and since unit U14a the same four for the machine with its peripherals, `Exec.hwio_safe`, `hwio_final`, `hwio_terminates`, `VerifiedImg.hwio`, and since unit U15a for the machine with its peripherals and the agents that write the function's globals, `Exec.hwenv_safe`, `hwenv_final`, `hwenv_terminates`, `VerifiedImg.hwenv`, and since unit U20a the same for a result with stops, `VerifiedImgStop.hw`, `hwio`, `hwenv`, in `RV32/Stop.lean`, and since unit U23a, without the termination statement, for a result that need not terminate, `VerifiedImgP.hw`, `hwio`, `hwenv`, in `RV32/Partial.lean`) with `Code.Loaded` and `Protected` as hypotheses as for RV64, and the Presburger certificate check the Lean checker runs. What `Meets` says is what a signature says: from every entry state with the precondition (called with a 2-aligned `ra` outside the code and a 16-aligned `sp`), every run stays in the function, never gets stuck, touches only the borrowed ranges (it writes only the read-write ones; a store is allowed only into a read-write byte range, covered and aligned), the stack region below the entry `sp`, never a byte of it below the current `sp` ("Accesses below sp" below), and words of the peripheral window, written only outside the blocks the model denies, with every read of the window an arbitrary word ("The peripheral window" below), with every read of a global (a constant range) a value any other agent may have written since the last step ("Global variables" below), terminates, and returns with `sp`, `gp`, `tp` and `s0` to `s11` unchanged and the postcondition (so far always `tt`). It says nothing about the values computed. That an entry state with the precondition exists is the theorem `pre_sat` above, so the statement is not vacuous (before 2026-12-04 an unsatisfiable `where` clause such as `0 < 0` still gave `proved` for a function that reads out of range, checked on `nc_sum`). `pre_sat` is about `Sig.spec`'s precondition and `Entry`, the definitions listed below; whether the precondition is the one a reader means is still read from `fn.sig` in the module. This lists what the result rests on.

| What | Where | How it is checked |
| --- | --- | --- |
| Decoding | `RV32/Isa.lean`, `RV32/Compressed.lean` (`decodeAt`) | Compared with llvm-mc by `scripts/rv32/check-decode.py`: every 16-bit parcel, and a seeded sample of 100,000 32-bit words, in CI's `core` job (LLVM 18; the encodings older llvm-mc decodes against the spec are accepted by class and counted). Since unit U19a the SYSTEM words of the sample are left to a fourth group, which takes every funct3, all 4096 CSR numbers and five `(rd, rs1)` pairs (163,840 words): the Zicsr forms are compared with llvm-mc, CSR names turned back into numbers with the same llvm-mc, and the forms with funct3 0 or 4 must not decode ("CSR instructions" below). The Rust mirror (`crates/nocompiler-rv/src/rv32.rs`) is compared with Lean on 1,085,584 inputs (`tests/rv32_decode.rs`). Not proved. |
| Instruction semantics | `RV32/Machine.lean` | By reading against the ISA manual; a few kernel-checked cases and runs of clang output (`TypedTests/RV32.lean`). Compared with qemu-riscv32 on 48 seeded random programs over the whole profile, compressed forms included, in CI (`crates/nocompiler-rv/tests/rv32_semantics.rs`). Misaligned accesses are not compared: the model has no step for them. The CSR instructions (unit U19a) are not compared either: qemu-riscv32's user mode runs no M-mode CSR, so the generator emits none. Their semantics are checked by reading and by the kernel-checked examples in `TypedTests/RV32.lean` only ("CSR instructions" below). |
| The step relations | `RV32/Step.lean` (`Step`, `HwStep`, `HwIoStep`, `HwEnvStep`, `Perm`, `InstrOk`, `ioWindow`, `ioDeny`) | By reading. The image is a list of segments (`Seg`: a base and 16-bit parcels; U9a): `Code.fetch` is the instruction of the first segment that has one at the pc, and a 32-bit instruction's second parcel is the next parcel of the same segment, never one of another. That the image and a loaded memory fetch the same instruction is proved (`Code.fetchMem_eq`). That a result about a function carries over to any image that fetches the same instruction at every pc of the function's code region is proved too (`Meets.congr_fetch`, `Meets.of_seg`, `RV32/Image.lean`), so a function checked on its own segment holds in an image with other segments. The permission is `rd`, `wr` and the stack region `stk` as a field of its own; since unit U8 an access to a byte of `stk` is allowed only if the byte is not below the sp of the state before the instruction, and (U8-5, U8-6) the bytes of `stk` that an instruction moves across the sp, in either direction, may hold any value afterwards (`Perm.lost`, `Perm.gained`, `Perm.Havoc`), and an instruction whose result has sp outside `[base, top]` of the stack region (the entry sp is `top`) is not a step (`Perm.spOk`; see "Accesses below sp" below). Since unit U14a a `lw` may also read a word of the peripheral window and a `sw` may write one outside the blocks of `ioDeny`, every byte of the window may hold any value after every step, `Perm.writable` holds the whole window, and `HwIoStep` is the machine with its peripherals ("The peripheral window" below). Since unit U15a the permission has a fourth field, the shared regions `sh`: every byte of them may hold any value after every step, `Perm.writable` holds them, and `HwEnvStep sh` is the machine with its peripherals and the agents that write them ("Global variables" below). Since unit U19a the state has the CSRs (`State.csr`), a CSR instruction needs its CSR in the tables `csrRead` and `csrWrite` (`InstrOk`), and every CSR may hold any value after every step of `Step`, `HwIoStep` and `HwEnvStep`, none of which says anything of `State.csr`; `HwStep` is deterministic and keeps a CSR's value ("CSR instructions" below). |
| Result definitions | `RV32/Spec.lean` (`Dom`, `Reach`, `Exec`, `Entry`, `Preserved`, `Spec`, `Done`, `VerifiedImg`, since unit U20a `Spec.DoneOrStop` and `VerifiedImgStop`, and since unit U23a `ExecP` and `VerifiedImgP`), `Core/Reach.lean` | By reading. A run returns to the entry `ra` (2-aligned, outside the code) with sp, gp, tp and s0 to s11 as on entry (sp 16-aligned at entry); no exit status, so no `onExit`. Not stated in `Spec` (so not trusted): the memory frame. It is a theorem in `RV32/Frame.lean`, `VerifiedImg.frame`: a run of a verified function leaves every byte the permission does not let it write as it was. That is what a caller will use (unit U9); no `proved` result states it yet. Since unit U20a a second form of result, `VerifiedImgStop c D entry spec stops`, also lets a run end at the entry of one of a list of stop addresses (`Spec.DoneOrStop`); `Spec.Done` and `VerifiedImg` are unchanged ("Stops" below). Since unit U23a a third form, `VerifiedImgP c D entry spec stops`, is `VerifiedImgStop` over `Core.ExecP` instead of `Core.Exec`: every prefix of every run is safe, and a run need not terminate ("Results that may not terminate" below). |
| The meaning of a signature | `RV32/Sem.lean` (`Meets`) with `Typed/Lang.lean` and the machine-free definitions of `Typed/Sem.lean` | By reading against D1–D5 of the soundness proof at 32 bits: `int(e)` modulo 2^32, capability ranges in `[0, 2^32]`, a word field is read as a 4-byte aligned little-endian word, and for riscv32 the syntax gives it 4 bytes (question 8 of docs/rv32/phase4-design.md, decided 2026-12-06 as question 2 (a) of docs/rv32/u18-loaded-ptr-design.md; the comment of `RV32/Sem.lean` still calls the reading provisional). The checker accepts word fields on borrowed ranges over parameters since unit U18a (Lean) and U18b (Rust, so `safe prove` gives `proved` with fields; "Word fields" below) and rejects tokens. A hand-written proof (`TypedTests/RV32Spec.lean`) shows `c.jr ra` meets the empty signature. Since unit U14a `Sig.Pre` also says that no capability and no byte of the stack region is in the peripheral window. Since unit U15a `Sig.spec` gives the permission the regions of the constant-range entry capabilities as its shared regions (`Cap.constRange`, `Sig.sharedRegions`, `Spec.shared`, `RV32/Spec.lean`). Since unit U20a `MeetsStop c D entry T σ stops` is `VerifiedImgStop` of the same `Sig.spec`; `Meets` is unchanged, and `MeetsStop` with no stops is `Meets` (`MeetsStop.nil_iff`, "Stops" below). Since unit U23a `MeetsP c D entry T σ stops` is `VerifiedImgP` of the same `Sig.spec`; since unit U23b the result `proved_may_loop` states it ("Results that may not terminate" below). |
| The image is in memory and nothing writable overlaps it | `Code.Loaded`, `Protected`, `Code.Aligned` (`RV32/Adequacy.lean`) | Hypotheses of `VerifiedImg.hw`; proved once for every program. Each is a statement about every segment of the image (U9a): `Code.Loaded` says that memory holds each segment (`Seg.Loaded`), `Code.Aligned` that each segment's base is 2-aligned, and `Protected` that no byte of any segment is writable; the gaps between segments are claimed to be nothing and `Protected` does not look at them (an image of a flash function and an IRAM callee does not cover the SRAM between them). Segments may overlap in the model; if two overlapping segments disagree `Code.Loaded` is false, so the hypothesis cannot hold (the theorem would be vacuous for that image, never wrong). The module of a function that calls nothing has one segment. The module of a closed set has one segment per function and states `theorem disjoint : code.Disjoint = true := by decide +kernel` (the segments do not wrap around the address space and are pairwise apart), from which `Code.exists_loaded` gives `theorem loaded : ∃ m, code.Loaded m`: some memory holds the whole image, so `Code.Loaded` is satisfiable and the result is not vacuous for that reason. Both are decided, not assumed. Assumptions about the loader, the caller and the hardware, not checked against the ESP32-C61 TRM. Flash code run in place (XIP): `Code.Loaded` says that the bytes the hart fetches from the segment's base are the bytes of the ELF image and stay so while the function runs; the model does not say what a store to such an address does. Mask ROM code (`--rom`, unit U17a): `Code.Loaded` says that the chip's ROM holds the pinned ROM image's bytes (ROM-1, "The ROM" below). IRAM code: `Code.Loaded` says that the whole segment was in IRAM when the function was entered. `Protected` is a hypothesis that the signature's writable regions and the stack region avoid the code bytes. With a read-write borrow (unit U7) it is a real condition on the caller (the range the caller passes must not overlap the code), not the empty one it was for read-only borrows; `pre_sat` shows that an entry state with it exists, and a read-write range that the precondition pins on the code makes `safe prove` refuse (`no satisfying assignment found`). A read-write borrow also means exclusive: nothing else, including an interrupt handler or another task, may touch the range during the call; `Separated` says only that the borrowed ranges of this call are apart. Writes to the code by anything else (another task, an interrupt handler, DMA) and an instruction cache that misses a write are outside the theorem. |
| The environment | assumed | See below. |
| The hardware implements RV32I, M, C and Zicsr | | Outside nocompiler. |

### RV32 variable shifts in the ROM division routines (U87)

The rule derives a byte index from a register holding `d` and a shift
amount `k`. The point must establish one of four windows with
`k ∈ {0, 8, 16, 24}` and `0 ≤ d < 256 * 2^k`. The RV32 soundness proof
uses the existing unsigned comparison and logical shift semantics.
The byte load still needs a readable range. No values in the ROM
lookup table are assumed. [Contracts and limits](../rv32/u81-u89.md).

### A closed set of functions (unit U9b, 2026-12-04)

`safe prove ELF --function A --ann A.ann --function B --ann B.ann ...` proves several functions of one image together when every function that one of them calls is another of them. No callee is assumed: each is proved in the same module, by the same checker, and the ledger says `callees_assumed: []` (and lists the callees proved with it in `callees_proved`). The module (`RV32Prove.set_<first function>`) has one `Fn` record per function, `prog : List Fn` with the callers first, and

```lean
theorem disjoint : code.Disjoint = true := by decide +kernel
theorem chk : NoCompiler.RV32.Prog.ok code prog = true := by decide +kernel
theorem loaded : ∃ m, code.Loaded m := NoCompiler.RV32.Code.exists_loaded code disjoint

theorem meets_i (T : NoCompiler.RV32.TokEnv) :
    NoCompiler.RV32.Meets code fn_i.fullDom fn_i.entry T fn_i.sig :=
  NoCompiler.RV32.Prog.sound code T prog chk fn_i (by simp [prog])
theorem pre_sat_i (T : ...) : ∃ a s, Entry fn_i.fullDom fn_i.entry s ∧ (Sig.spec fn_i.sig T).pre a s ∧
    Protected code (...) := fn_i.pre_sat_in code T (Prog.check_of_mem code prog chk fn_i _) fn_i.fullDom wit_i (by decide +kernel)
theorem proved_i (T : ...) : Meets ... ∧ (∃ a s, ...) ∧ ∃ m, code.Loaded m := ⟨meets_i T, pre_sat_i T, loaded⟩
theorem proved (T : ...) : (proved_0's statement) ∧ (proved_1's statement) ∧ ... := ...
```

`safe prove` audits `proved` (its axioms are the standard three) and the text (`lean::audit_set`: exactly these theorems, once each, and none of the banned words). `Prog.ok` says that every function is accepted by `Fn.check` on the image and that every entry of its callee table is a function later in the list with the same entry, signature and full region, so a call never goes to a caller or to itself (no recursion). `Prog.sound` (`RV32/Sound/Prog.lean`) turns that into `Meets` for each function.

What a call is, as the theorem reads it (`Fn.callAfter`, `RV32/Check.lean`; `call_sound`, `RV32/Sound/Call.lean`). A call is `jal ra`, `c.jal`, or `jalr ra` through a register that holds a known constant (the `auipc` the compiler puts before it). The target is a callee in the function's table, at an even address, in a region apart from this function's except for the fixed ROM helper pair described below; its signature is not `partial` unless the caller's is (unit U23c, "Results that may not terminate" below) and its only capabilities are borrowed global variables that this function covers (unit U15b, "Global variables" below) and (unit U22a) ranges the call lends from this function's argument borrows ("Lending a range" below; unit U22b, with fields, "Lending fields"; unit U22c, from its stack, "Lending the stack"); its `in` registers have the types it asks for, its entry constraint follows and sp is a multiple of 16; the callee's stack, below the current sp, fits in this function's `stack`. After the call `sp`, `gp`, `tp` and `s0` to `s11` and the stack slots keep their types (but, unit U22c, the slots a range lent `rw` from the stack meets), the `out` registers have the callee's types (its `out` variables renamed to fresh ones), the callee's exit constraint is a fact, and every other register, `ra` included, is an unknown word. Soundness is `Reach.bind` (`RV32/Call.lean`): the callee's run is a run under the caller's permission once the callee's permission is nested in it (`Perm.Nest`: the callee's stack region, `stack` bytes below the sp at the call, lies inside the caller's, and each range of the callee lies inside a range of the caller, unit U15b), and while the callee's sp stays between its own bounds, which every step of its run requires (`spOk`), the stack bytes its sp moves across are the same set for the callee and for the caller (`Nest.lost_rev`, `Nest.gained_rev`), so the havoc of the callee's run is the caller's own. Nothing about the callee is assumed except its own `Meets`, which the same theorem proves. `Meets` for a function with callees is stated on its full region (`fullDom`: its own parcels and every callee's), so `Entry` asks `ra` to be outside all of it.

Refused, with a `[call]` message at the instruction and status 1: a target that is not a function of the set (the message names the function symbol, if there is one, and says to add it to the set or to assume it, `--assume`, unit U9c below), a target in the ROM region (`0x40000000` to `0x407fffff`) that is not a function of the set (without `--rom` the image has no bytes there; with it, see "The ROM" below), a recursive call or a cycle in the callee table, a call through a register whose value is not a known constant, a callee with a capability other than a global variable this function covers (unit U15b) or a range this function lends (unit U22a), or (unit U23c) with a `partial` signature called from a total function, a callee whose exit constraint is false (it never returns: on RV32 a total `Meets` for such a function holds only when no entry state satisfies its precondition, docs/rv32/phase5-widening-design.md "P4"), and a call whose entry constraint, argument types or stack do not follow. Each of these is refused only on a path that may be taken: at a point whose facts contradict each other the call is accepted and nothing is asked of its callee (unit U11, "Dead points" below). A callee that touches peripheral registers is checked like any other function: since units U14b and U14c the checker accepts a `lw` of a word of the window and a `sw` of a word outside the blocks of `ioDeny` (docs/rv32/u14-periph-design.md), so a closed set such as `get_act_lp_dbias` with `efuse_hal_blk_version` is proved, and any other access to the window is `[load]` or `[store]`.

[U53–55 and U57](../rv32/u48-u60-batch.md#追補) also check transfers inside a single code region. An internal non-linking indirect jump must pass the edge checks for every possible destination. In a stack-neutral mutual tail component, each explicit partial entry has its own `MeetsP` theorem over the complete adjacent region. Its return address must be outside that region. The internal jumps are ordinary loop edges. No proof assumes another member's contract.

[U66–68](../rv32/u66-u80.md) covers four physical save/restore pairs (0, 4, 8/10 and 12) for eleven pinned callers. The proof image can combine overlapping segments from the fixed ROM only when every overlapping parcel agrees. Each function retains its own domain and every frame still checks all three complete slices. Sharing bytes does not by itself authorize a call across overlapping domains.

U75 uses the existing stack bounds and alignment of the caller to discharge ordinary call preconditions. The kernel derives these facts from the entry conditions via `spFacts_holds`. Neither a writable stack region nor its alignment alone establishes the non-nullness of an arbitrary pointer.

U53 allows fixed ROM helpers with a common suffix when the kernel matches both complete fragments against the image. In particular, the final 12 bytes of `restore_4` are `restore_0`. The caller body must remain separate from the callee's full region. The [U35 ROM flush call](../rv32/u32-u36-rom.md) from 0x40025512 to 0x40025368 may share the complete 12-byte save and restore fragments at 0x40034f22 and 0x40034f46. The image contains each fragment once. `Fn.callDomOk` checks that the caller body stays disjoint from the callee's full region and that both possible return PCs lie outside it. `callDomOk_sound` uses the decoded length to establish the actual return condition. The callee still needs a separate stack frame.

Still assumed, as for a single function: that the callee runs the code the ELF holds (`Code.Loaded`, now of every segment), the environment of "Accesses below sp" and below, and that the region between two segments holds nothing the model reads (`Protected` is about the segments only). The functions of the set are the ELF's `STT_FUNC` symbols, taken with their address and size; two names of one function (an alias at the same address) overlap and are refused (`REJECTED [set]`, and `Code.Disjoint` in the module).

### Dead points (unit U11, 2026-12-05)

`Fn.dead S` (`RV32/Check.lean`) holds when the facts of a type contradict each other: for some fact `p` of `S`, the entailment procedure proves `¬p` from the point's facts and the global ones (the goal is `¬p`, not `ff`, because the procedure keeps only the facts that share a variable with the goal). An edge from a dead type is accepted whatever its target (`Fn.edgeOk`), and so is the instruction at a point with a dead type (`Fn.instr`). No state has a dead type (`Holds.not_dead`, `RV32/Sound/Basic.lean`), so the invariant of `Fn.check_sound` never puts the run at such a point: the theorem statement, the trusted base (`Step`, `Spec`, `Machine`, `Isa`, `Compressed`, `Adequacy`) and the text the audit pins are unchanged. A call at a dead point adds nothing to the callee table (the table holds only functions of the set, and the call rule is never asked there), so the table, `Prog.ok` and, for a function whose only call is dead (`check_lock_nonzero`: `callees = []`), `Fn.check_sound`'s `hnc` still mean what they did: the dead call is never made on a run from an entry state that meets the precondition. Whether the callers meet that precondition (`a0 ≠ 0` for `check_lock_nonzero`) is theirs to show, as for any precondition; a precondition that no state meets is caught by `pre_sat`, as before, so a dead entry does not make a vacuous `proved`. Nothing new is assumed. See docs/rv32/u11-noreturn.md.

### Tail calls (unit U12, 2026-12-05)

A tail call is a jump without link out of the function: `jal x0` (`c.j`) to an address outside its parcels, or `jalr x0` through a register that holds a known constant (`auipc t1` + `jalr x0`), whose target is a callee of the function's table (`Fn.tailOk`, `RV32/Check.lean`; `tail_sound`, `RV32/Sound/Tail.lean`). The jump links nothing, so the callee is entered with this function's entry `ra` and returns to this function's caller. At the jump the checker asks what it asks at a call, the callee's `in` registers, its entry constraint and an even target, and what it asks at a `ret` (`Fn.keptOk`): `ra`, `sp`, `gp`, `tp` and `s0` to `s11` hold their entry values, so the frame is torn down. The callee's `stack` must fit in this function's (`g.stack ≤ f.sig.stack`, both measured from the same sp), and this function's `out` registers and exit constraint must follow from the type after the callee returns (`Fn.exitOk` on `afterCall`, with no slot, since the frame is gone). Soundness is the call's (`VerifiedImg.call`, `Perm.Nest` with the callee's stack region at the top of this function's): every way the callee returns is a way this function returns (`Spec.Done`: `pc` is the entry `ra`, the kept registers as on entry, the exit). Unlike a call, the callee's region need not be apart from this function's; it is a part of `fullDom`, as for a call. The theorem statement, the trusted base and the text the audit pins are unchanged.

For inter-function calls represented by the callee table, a tail target is a callee like any other: it is in the table, so a function with a tail call never gets `callees = []` (a tail call to a function that is not in the table is refused, `tailOk` looks the target up), it is in the set's call graph, so a cycle through a tail call is refused (`[call]`, "the functions call each other in a cycle", and `Prog.ok`, which wants each callee after its caller), and it may be an assumed callee (`--assume`, `proved_assuming`); an assumed callee must still pass the screen, which refuses one that itself makes a tail call. An unresolved indirect jump can also stay within the function. The checker reports that uncertainty separately, as it does a target known only from the register type. For external tail calls found by the scan, the following failures give `[call]` and a message that starts "a tail call (a jump without link out of the function)": a target not in the set (the message names it and says to add `--function`), in the ROM without its function in the set ("The ROM" below), a frame not torn down or a kept register not restored, a callee whose `stack` is larger than this function's, and an exit that does not follow from the callee's. The Rust checker also refuses a tail call to a callee whose exit constraint is false (it never returns), as at a call; Lean accepts it (the callee's `Meets` never reaches `Done`), so Rust is the narrower of the two. Nothing new is assumed. See docs/rv32/u12-tail.md.

### An assumed callee, `proved_assuming` (unit U9c, 2026-12-04)

`safe prove ELF --function A --ann A.ann --assume SYM=SYM.ann` proves `A` (and any other `--function`) without proving the callee `SYM`. The callee's bytes (its ELF symbol's address and size) are a segment of `code`, so `Code.Disjoint`, `Code.exists_loaded` and the apartness of its region from the callers' (`Dom.apart` in the call rule) cover it as they cover a proved function. Its signature is the header of `SYM.ann`; nothing else of that file is read. A `proved_assuming` result is

```lean
def assumed : List (Word × Typed.Sig × Dom) := [(0x408002c4#32, asig_0, [(0x408002c4#32, 6)])]
theorem chk : NoCompiler.RV32.Prog.okA code assumed prog = true := by decide +kernel
theorem meets_i (T : NoCompiler.RV32.TokEnv)
    (hA : ∀ p ∈ assumed, NoCompiler.RV32.Meets code p.2.2 p.1 T p.2.1) :
    NoCompiler.RV32.Meets code fn_i.fullDom fn_i.entry T fn_i.sig :=
  NoCompiler.RV32.Prog.soundA code T assumed hA prog chk fn_i (by simp [prog])
theorem pre_sat_i (T : ...) : ... -- as for a closed set; it does not use hA
theorem proved_i (T : ...) (hA : ...) : Meets ... ∧ (∃ a s, ...) ∧ ∃ m, code.Loaded m
theorem proved (T : ...) (hA : ...) : (proved_0's statement) ∧ ...
```

The hypothesis `hA` is the whole assumption: every assumed callee, run from its entry on its own bytes in `code`, meets its signature on its own region (`Meets code p.2.2 p.1 T p.2.1`, for the same `T`). `Prog.okA` accepts a callee in a caller's table when it is a later function of the list (as `Prog.ok`) or an entry of `assumed` with the same entry, signature and region. The text audit (`lean::audit_set`) pins the hypothesis verbatim in `meets_i`, `proved_i` and `proved`, and pins `def assumed` and each `asig_k` as the checker wrote them (they come from the `.ann` header the output prints), so a module that weakens, drops or renames the hypothesis is `audit-failed`. `pre_sat_i` is unconditional: the callers' preconditions are satisfiable whatever the callee does. The axioms are the standard three, as before.

What `proved_assuming` means, and what it does not. It means: if every contract listed in the output (`assumes SYM@ADDR: SIG`, and the ledger's `callees_assumed` with name, address, signature and byte count) holds for the bytes the ELF has at that address, then every function proved in the run meets its signature. **The tool does not check those contracts.** It does not check that `SYM`'s bytes meet the signature, that they stay inside their region, that they return, or that the stack figure is right. A false contract makes the result true and empty: the hypothesis can be false in the model for a callee that

- reads or writes a peripheral register other than as a `lw` of a word of the window or a `sw` of a word outside the blocks of `ioDeny` (P5 of docs/rv32/phase5-widening-design.md): the model has no step for the access and `Meets` is false. Since unit U14a such a `lw` or `sw` is a step, so P5 is closed for them in the theorem, and since unit U14d the screen below lets a callee that makes only those accesses through (`get_act_hp_dbias` with `efuse_hal_blk_version`, which reads EFUSE0, assumed is `proved_assuming`); it still refuses one whose access at a constant address the model has no step for;
- never returns (P4): the total `Meets` of RV32 then needs a precondition no state satisfies, or `Meets` is false (since unit U23c a callee whose signature is `partial` is assumed with `MeetsP`, which does not say that it returns; its callers are `partial` too, and their results do not say that they return either);
- calls or jumps out of its own bytes: its region would have to hold the callee's callees, and the region assumed is its own symbol;
- reads or writes a global variable its signature does not name, or stores into one it names read-only (since unit U15d the screen below refuses such an access at a constant address, gp-relative ones included when the signature has `in gp`);
- reads or writes through a pointer its signature does not describe, or has a stack figure that is too small.

The assumption is a proposition about concrete bytes, so it is not false by construction as an assumption about a cut-out image would be (P2), and it can be discharged later: if the same callee is proved with `--function SYM --ann SYM.ann` (the closed-set route), its `Meets` for the same bytes and signature is `hA`. `lean/TypedTests/RV32Call.lean` does exactly that for `esp_system_get_time_resolution`: `getres_assuming` is `Prog.soundA` with the hypothesis open, `timeRes_assumption` proves the hypothesis from the closed-set `Meets` of the same bytes, and `getres_discharged` is the unconditional result. `lean/TypedTests/RV32IoAssume.lean` does the same for `efuse_hal_blk_version`, a callee that reads the peripheral window, assumed by `get_act_hp_dbias` (`hp_assuming`, `blk_assumption`, `hp_discharged`; unit U14d).

A screen on the callee's disassembly (`rv32::assume::screen`, a Rust heuristic) refuses a callee that visibly makes the hypothesis false. It is not a proof and it is not part of the theorem. It checks, on the instructions of the symbol's range: every parcel decodes to an RV32IMC instruction the model has; every load or store whose address is a constant (made by `lui`, `auipc`, and `addi` or `add` of known constants along the paths from the entry, keeping where paths meet only the constants they agree on) and that touches the peripheral window `0x60000000..0x600cffff` is one the model has a step for, a 4-aligned `lw` of a word of the window or a 4-aligned `sw` of a word apart from every block of `ioDeny` (unit U14d; before it, every `lui` or `auipc` that built an address in `0x60000000..0x7fffffff` was refused); every other load or store at a constant address lies, byte by byte, inside the constant-range capabilities of the callee's signature (its `global` lines or `borrow N ↦ ..` with numbers), inside a read-write one for a store, and is aligned to its width (unit U15d; a gp-relative address is a constant when the signature has `in gp: int(N)`, gp being N, and an access from gp without that clause is refused); no load at a constant address, of the window or of a global, is inside a loop, between a backward branch or jump and its target (every such read is an arbitrary word, so a loop that waits on one may not terminate in the model; unit U15d for globals), unless (unit U23c) the callee's signature is `partial`, whose hypothesis (`MeetsP`) does not say that it returns, and the same for a CSR read; no instruction writes `gp` (unit U15d, as `[gp]` for a checked function); no call (`jal`/`jalr` that links) and no jump through a register except `ret`; every branch and jump lands on an instruction inside the symbol, and control cannot run off its end; a `ret` is reachable from the entry, and from every instruction reachable from the entry some `ret` is reachable (so no dead-end loop, trap or `j .`). What it cannot see: a peripheral or a global reached through a pointer or through an address loaded from memory (a literal pool does not decode and is refused, but a `lw` from RAM is not followed), an access on a path where the constants disagree, a loop that has an exit but does not terminate (one whose exit depends on a value of the window read once before it included), a wrong stack figure, and an access through a register the signature does not describe. A callee that passes may still have a false contract.

A callee with no bytes in the ELF (no function symbol, or size 0) is refused (`REJECTED [assume] its bytes cannot be read from the image`). A ROM function has bytes only in the ROM image: with `--rom` (unit U17a, "The ROM" below) it can be assumed, and the hypothesis is then about the ROM image's bytes; without it, it is refused like any callee with no bytes, and so is a call to a ROM address (`[call]`). An assumed name that is also a function of the set, or that no function of the set calls, is refused.

### The ROM (unit U17a, decided 2026-12-06)

`safe check|prove ELF --rom ROM.elf --function ...` reads ROM functions from the published ELF of the ESP32-C61 mask ROM, `esp32c61_rev100_rom.elf` of esp-rom-elfs 20260528 (the version ESP-IDF v6.1.1 pins in `tools/tools.json`; `tests/rv32/fixtures/esp32c61_rev100_rom.txt` has the URL and both hashes). The tool pins its sha256, `c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e`, and refuses any other file (status 3, `[rom] sha256 ... is not that of esp32c61_rev100_rom.elf`). Design: docs/rv32/u17-rom-design.md, option (b).

- A `--function` or `--assume` name that the firmware has no `STT_FUNC` symbol of in a section is looked up in the ROM image. The firmware's own names for ROM functions are absolute symbols (`NOTYPE`, or `FUNC` such as `__lshrdi3`) at the ROM's jump-table entries, which name no bytes of the firmware. The ROM function's bytes are a segment of `code` like any other, so `Code.Disjoint`, `Code.exists_loaded`, `Protected` and `pre_sat` cover them, and a closed set with ROM functions is `proved` with no hypothesis, its module stating `disjoint` and `loaded` over segments from both files. An assumed ROM function (`--assume`) is `proved_assuming`, with `hA` about the ROM image's bytes and the same screen.
- Firmware calls a ROM function through its jump-table entry: the ROM's `.fixed.text` is a table of 4-byte entries `__call_IMPL`, each one `jal zero, IMPL`. A call from a function of the set to an entry whose implementation is in the set, or assumed, adds the entry to the set as a function of its own 4 bytes (refused unless they decode to one 32-bit `jal zero`), with the signature of the implementation's `.ann`. Its `jal zero` is a tail call to the implementation (unit U12), so the entry is checked and proved like any member, and its theorem is about the 4 bytes cut out, whatever the symbol says of their size (the symbol is `NOTYPE` with size 0). The output lists the entries after the functions given.
- (Unit U17b) A `global` line may name an object of the ROM image, in the `.ann` of a ROM function or of a firmware function (the paragraph "The ROM's objects" of "Global variables"). `__global_pointer$` in a ROM function's `.ann` is the firmware's symbol, the value ESP-IDF keeps in gp.
- `software_reset` and `software_reset_cpu`, and their entries (`__call_software_reset`, `__call_software_reset_cpu`; the firmware's `esp_rom_software_reset_system` and `esp_rom_software_reset_cpu`), are refused by address: named (`REJECTED [set]`), assumed, or called (`[call]`). Their bytes set the reset bit of an LP_AON register and return, so the checker would prove that they return; on the chip they reset it. This is a case where IO-3 ("The peripheral window") is false, closed by name, not by the model.
- A result whose image holds ROM bytes says `rom esp32c61_rev100_rom.elf sha256 c4ee…` on its line, and its row and ledger entry carry `rom` (file, name, sha256). A set with nothing from the ROM does not, even with `--rom`.

What a result with ROM bytes rests on, beyond what any result rests on:

| ID | Assumption | Where it is used |
| --- | --- | --- |
| ROM-1 | The chip's mask ROM (`0x40000000..0x4003ffff`) holds the bytes of `esp32c61_rev100_rom.elf` with the sha256 above, at the addresses of its sections. | `Code.Loaded` of the ROM segments, the hypothesis of `VerifiedImg.hw` and the variants after it, read as for flash code run in place: the bytes the hart fetches there are the ELF's. A mask ROM is not written, so "they stay so while the function runs" holds physically. |

Not checked: that the board's chip is revision v1.0, the only one esp-rom-elfs 20260528 has a ROM ELF for. ESP-IDF builds for a minimum revision of v1.1 add `esp32c61.rom.eco4.ld`; whether the v1.1 mask ROM has the same bytes is not known, and neither is the revision of the M5Stack Core Matrix's chip. Nothing compares the ELF with the chip's ROM (reading it out with `esptool` is the human's step, docs/rv32/u17-rom-design.md question 2 (b)). Lean is unchanged: its checker and theorems do not look at which file a segment came from.


### Accesses below sp (units U8, U8-5 and U8-6, decided 2026-12-04)

Interrupt handlers write below the sp of the code they interrupt, so a stack byte below the current
`sp` may change at any moment. The permission therefore carries the stack region as a field of its
own, and `InstrOk` reads it at the sp of the state the instruction starts in. The definitions, as
they are in `lean/NoCompiler/RV32/Step.lean` (`Perm`, before: `rd` and `wr` only, with the stack
region `[sp0 - stack, sp0)` as the last element of `wr`; `InstrOk`, before: `P.canRead (ea s rs1 off) w`
and `P.canWrite (ea s rs1 off) w`, with `canRead` and `canWrite` taking no sp):

```lean
structure Perm where
  rd : List Region      -- readable only
  wr : List Region      -- readable and writable
  stk : Region          -- the stack region [sp0 - stack, sp0), `Spec.stackRegion`

def Perm.stackAt (P : Perm) (sp x : Word) : Prop := P.stk.mem x ∧ sp.toNat ≤ x.toNat
def Perm.readableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.rd ++ P.wr, r.mem x) ∨ P.stackAt sp x
def Perm.writableAt (P : Perm) (sp x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stackAt sp x
def Perm.writable (P : Perm) (x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x

def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (s.reg Reg.sp) (ea s rs1 off) op.width
  | .store op rs1 _ off, s => P.canWrite (s.reg Reg.sp) (ea s rs1 off) op.width
  | _, _ => True
```

`Spec.perm` gives `stk := stackRegion s sp.stack` and no longer adds the stack region to `wr`. What
this says: a load or store that touches a byte of the stack region lower than the sp of the state
before the instruction is not a step (`Step` has no successor, so the run is stuck and `Meets` fails).
`Perm.writable` (the stack region whatever sp is) is what `Protected` and the memory frame
(`Step.frame`, `VerifiedImg.frame`) read, so they do not depend on a state. The abbreviations
`Reg.ra`, `Reg.sp`, `Reg.gp`, `Reg.tp` moved from `Spec.lean` to `Step.lean` unchanged (both files are
trusted). Bytes outside the stack region are not tied to sp.

The gap that was open after U8-1 (decided closed 2026-12-04, unit U8-5). A program that stores a word
at `sp - 4`, raises sp above it, lowers sp again and loads the word never touches a byte below the
current sp at the moment of an access, so U8-1 alone accepts it, while an interrupt between the two sp
moves may overwrite the word. `Step` now closes it. Its constructor takes a third condition, with
`Perm.lost` and `Perm.Havoc` (`RV32/Step.lean`; before, `Step.exec` had no such condition and the
state after the instruction was `exec`'s result):

```lean
/-- The bytes of the stack region that an sp change from `sp` to `sp'` puts below the stack pointer. -/
def Perm.lost (P : Perm) (sp sp' x : Word) : Prop := P.stackAt sp x ∧ ¬ P.stackAt sp' x

/-- `s'` is `s₁` except that the lost bytes may hold any value. Only memory differs. -/
structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → s'.mem x = s₁.mem x

inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.Havoc s s₁ s' → Step c P s s'
```

What this says (U8-5; U8-6 below makes the havoc symmetric): when an instruction takes sp from `sp` to `sp'`, every byte `x` of the stack region
with `sp ≤ x < sp'` (as numbers, the order `stackAt` uses) may hold any value in the next state. An
instruction that does not raise sp loses nothing (the result was `exec`'s, `Perm.Havoc.eq_of_sp`; since unit U14a every byte of the peripheral window is havoced at every step too, so the result is `exec`'s outside the window, `Perm.Havoc.mem_of_sp`, "The peripheral window" below), and
an sp that wraps around raises nothing in this order, as in `stackAt`. Why this covers the
interrupts: a byte below sp cannot be accessed (U8-1), so what an interrupt writes to it while it is
below sp is seen only after sp has been lowered past it again, and at that moment the byte may hold
any value, which is what the havoc at the raise gives. Any number of interrupts is covered, since
the value is arbitrary. The slot discipline of the checker is now what makes the soundness proof go
through (`Holds.havoc`: a kept slot is never among the lost bytes, since raising sp drops the slots
below the new sp), not a gap in the trusted base outside the theorem; `lean/TypedTests/RV32Frame.lean`
has `Relower.relower_not_meets`, a legal run of the refused `relower` code in which the slot holds
1 and s0 is not restored, so the code does not meet `frame`'s signature.

The machine and the frame are unchanged. `HwStep` is still deterministic and has no interrupts; its
result is one of the results `Step` allows (the no-havoc choice, `HwStep.toStep`), so
`Exec.hw_safe`, `hw_final`, `hw_terminates` and `VerifiedImg.hw` keep their statements; the converse
`Step.toHw` now says `∃ s₁, HwStep s s₁ ∧ P.Havoc s s₁ s'` (before: `HwStep s s'`). The lost bytes
are bytes of `P.stk`, which `Perm.writable` holds whole, so `Step.frame` and `VerifiedImg.frame` are
as before.

The two gaps that were open after U8-5 (decided closed 2026-12-04, unit U8-6). U8-5 havoced the stack
bytes only when sp was raised past them, and `Step` did not look at where sp ended up. So (1) an
instruction that raised sp above the entry sp was a step, and the model then tied nothing in the
caller's frame to sp (the checker alone forbade it); (2) a stack byte that was below sp at the entry
was not havoced when sp was first lowered to it, so a read of it saw the entry state's value although
an interrupt may have written it while it was below sp. `Step` closes both, with `Perm.gained`, `Perm.top`
and `Perm.spOk` (`RV32/Step.lean`; before: the definitions of U8-5 above, with `Step.exec` taking no `spOk`
premise and `Perm.Havoc.mem` taking only `¬ P.lost ...`):

```lean
/-- The bytes of the stack region that an sp change brings from below the stack pointer to not below it. -/
def Perm.gained (P : Perm) (sp sp' x : Word) : Prop := ¬ P.stackAt sp x ∧ P.stackAt sp' x

/-- The top of the stack region, `base + size`: the entry sp for a region made by `Spec.stackRegion`. -/
def Perm.top (P : Perm) : Word := P.stk.base + BitVec.ofNat 32 P.stk.size
/-- `sp` is not above the top of the stack region (U8-6) and, since the wrap-around fix, not below its
    base either: compared as numbers, as `stackAt` compares. -/
def Perm.spOk (P : Perm) (sp : Word) : Prop := P.stk.base.toNat ≤ sp.toNat ∧ sp.toNat ≤ P.top.toNat

structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) x →
    s'.mem x = s₁.mem x

inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.spOk (s₁.reg Reg.sp) → P.Havoc s s₁ s' → Step c P s s'
```

What this says. When an instruction takes sp from `sp` to `sp'`, every byte `x` of the stack region
between the two, as numbers (`sp ≤ x < sp'` when sp rises, `sp' ≤ x < sp` when it falls), may hold any
value in the next state: a byte that goes below sp (`lost`) or comes back from below it (`gained`) was or
is a byte an interrupt may write, and the value it has when it is accessible again is arbitrary. With
the stack accesses of U8-1 this gives, for every byte of `P.stk` a run can read: it holds a value the run
stored while the byte was not below sp, or an arbitrary one, whatever the interrupts did while the byte was
below sp. At the entry sp equals the top, so every byte of the region is below sp, and the first lowering
makes the bytes it reaches arbitrary (`TypedTests/RV32Frame.lean`, `Lower.lower_not_meets`: `addi sp, -16`
then a read of a word nothing stored does not meet a signature that gives s0 back).

The comparison and the wrap-around. `spOk` compares `sp.toNat` with `base.toNat` and `top.toNat`, the order
`stackAt`, `lost` and `gained` use, so one order decides the accesses, the havoc and the bounds. `top` is
`stk.base + size` in `Word` arithmetic, which is the entry sp for `Spec.perm` whatever `stack` is
(`sp0 - n + n`, the wrap-around cancels, `Spec.top_of_stk`); with `stack ≤ sp0`, which `Sig.Pre` gives, the
region does not wrap and `base.toNat = sp0 - stack`. The upper bound is `≤`: an instruction that leaves sp
equal to the entry sp is a step, so a function that returns with sp as it was, and a function with `stack 0`
that never moves sp, are still steps (`TypedTests/RV32Spec.lean`, `meets`). The lower bound closes the wrap:
an sp that a subtraction wraps below 0 is a number near 2^32, above the top, and an sp that an addition
wraps past 2^32 to a small number (say `sp0 = 0xFFFFFFF0` and `addi sp, sp, 16` giving 0), like an sp
lowered below the bottom of the region, is below the base, so none of them is a step: the run is stuck and
`Meets` fails (`TypedTests/RV32Frame.lean`: `Stuck.raise_wrap_not_meets`, `Stuck.lower_below_base_not_meets`,
`Raise.raise_not_meets`). With the upper bound alone the wrap case passed, every byte of the region counted
as at or above sp, and a slot kept its value although on hardware the save area below a small sp wraps to
just under 2^32; that residual (which rested on the unchecked fact that no RAM of the ESP32-C61 is there) is
closed, and no longer an assumption. sp is thus always within `[sp0 - stack, sp0]` as a number, and the
interrupt's save area is assumed to lie below the current sp within the stack of the task, as the next list
says. The checker's sp rule gives only `sp0 + c`, `-stack ≤ c ≤ 0`, so it never relied on the wrap.

The machine and the frame are as after U8-5. `HwStep` is still deterministic and has no interrupts; where
`Step` allows an instruction at all, the machine's result is one of the results it allows (the no-havoc
choice, `HwStep.toStep`, whose statement is unchanged: its premise is a `Step` from the same state, which
carries the `spOk` of the result), so `Exec.hw_safe`, `hw_final`, `hw_terminates` and `VerifiedImg.hw` keep
their statements; `Step.toHw` still says `∃ s₁, HwStep s s₁ ∧ P.Havoc s s₁ s'`. The bytes `Step` frees,
the lost and the gained ones, are bytes of `P.stk`, which `Perm.writable` holds whole, so `Step.frame`
and `VerifiedImg.frame` are as before. `Step.inv` now also returns `P.spOk (s₁.reg Reg.sp)`.

What the soundness proof of the checker uses. `Holds` carries two more facts: the current sp is within
`[sp0 - stack, sp0]` (`spLe`, from which `spOk` follows; the lower half comes from the sp rule's `-stack ≤ c`)
and every slot is at or above the current sp (`slotsAbove`, so a
kept slot is neither lost nor gained when sp moves). Both are properties of the checker's rules (the sp
rule gives `sp0 + c` with `c ≤ 0` and drops the slots below the new sp), not extra premises of the theorem.

What the havoc does not cover, and what is assumed:

- Of the memory a function holds, it covers bytes of the stack region only, `[sp0 - stack, sp0)` (since
  unit U14a the havoc also covers every byte of the peripheral window, which no capability and no stack
  byte meets; "The peripheral window" below). Bytes outside it are tied to sp by
  nothing in the model. The signature's writable and readable regions are assumed not to be below the sp
  of the code (the callers' buffers are above the callee's frame), as interrupts are assumed to write only
  below sp. (Since U8-6 an sp above `sp0` is excluded by `Step`, so a function cannot put caller memory
  below its own sp by raising it: the gap "a function that raises sp above `sp0` would put caller memory
  below sp without a havoc" is closed.)
- (Closed in U8-6.) A byte of the stack region that was below sp at the entry used to keep the entry
  state's value when sp was first lowered past it. It is now havoced then (`Perm.gained`), so a
  hand-written `Spec` whose `pre` or `post` constrains stack bytes below the entry sp no longer asks the
  proof to trust an unchanged value.
- The stack the signature's `stack n` gives must leave room for what an interrupt saves below sp (the
  task's stack is larger than `n`, the interrupt's save area fits beyond `[sp0 - n, sp0)`); the model does
  not contain the stack guard (`esp_hw_stack_guard_*`), which would panic if it did not.
- ESP-IDF's GCC emits no access below sp (no red zone, as the RISC-V psABI has none; not checked).
  An access below sp is stuck (U8-1), so such code is not proved.
- Interrupt handlers write only below the current sp of the interrupted code (as a number, the order
  above) and to memory the verified function holds no permission for, and restore every register (the
  list below).

### The peripheral window (unit U14a, decided 2026-12-05)

Peripheral registers are not memory: a read may return a different value each time, and a read or a
write may change the peripheral's state. The design and the choices are docs/rv32/u14-periph-design.md
(options (a), (h), 3 (iii), 4 (i), 5 (a), 8 (a), approved 2026-12-05). The definitions, in
`lean/NoCompiler/RV32/Step.lean`:

```lean
def ioWindow : Region := ⟨0x60000000, 0xD0000⟩          -- 0x60000000..0x600CFFFF, TRM v1.0 table 5.3-1
def ioDeny : List Region := [⟨0x60002000, 0x344⟩, ...]   -- 29 ranges no store may write
def ioMem (x : Word) : Prop := ioWindow.mem x
def ioWritable (x : Word) : Prop := ioMem x ∧ ∀ r ∈ ioDeny, ¬ r.mem x

def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ ∀ i, i < 4 → ioMem (ea s rs1 off + BitVec.ofNat 32 i))
  | .store op rs1 _ off, s => P.canWrite (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ ∀ i, i < 4 → ioWritable (ea s rs1 off + BitVec.ofNat 32 i))
  | _, _ => True

structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) x →
    ¬ ioMem x → s'.mem x = s₁.mem x

def Perm.writable (P : Perm) (x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x ∨ ioMem x

inductive HwIoStep : State → State → Prop
  | step {s s₁ s' : State} :
      HwStep s s₁ → s'.regs = s₁.regs → s'.pc = s₁.pc → (∀ x, ¬ ioMem x → s'.mem x = s₁.mem x) →
      HwIoStep s s'
```

and in `RV32/Sem.lean` two more conjuncts of `Sig.Pre`:

```lean
    (∀ c ∈ σ.entryCaps, ∀ x, Cap.fp ι F c x → ¬ ioMem x) ∧
    (∀ x, (Spec.stackRegion s σ.stack).mem x → ¬ ioMem x)
```

What this says.

- The window is the same for every function. `Perm`, `Spec.perm`, `Meets` and the `.ann` syntax do not
  change; the window and the deny-list are constants of the trusted base.
- A load may read a word of the window: width 4, which in RV32IMC is `lw` (and `c.lw`), and
  4-aligned, because `exec` has no result for a misaligned access. A store may write such a word (`sw`)
  when none of its bytes is in a block of `ioDeny`. A 1- or 2-byte access to the window, and a store
  into a denied block, is not a step: the run is stuck and `Meets` fails.
- After every step every byte of the window may hold any value. So a read of a peripheral register
  returns an arbitrary word, two reads of one register may return different words, and what a store
  writes there is not read back. `TypedTests/RV32Io.lean` (`Twice.twice_not_meets`) shows a function
  that reads one word of the window twice and loads from address 0 when the values differ: it does not
  meet the empty signature (a model in which the window keeps its value would let it).
- The frame (`Step.frame`, `VerifiedImg.frame`) says the bytes the permission does not make writable
  are unchanged; `Perm.writable` holds the whole window, the denied blocks included, so the frame
  states that peripheral registers may change. `Protected` asks that no segment of the code is in the
  window.
- The hatch is closed in the theorem. Before U14a an `.ann` could give a peripheral register as a
  borrowed range (`borrow t ↦ bytes[80] ro`, `where t = 1611352064`, `0x600B4800`, EFUSE0, for
  `efuse_hal_get_minor_chip_version`), and `safe prove` said `proved` about a model where the register
  keeps its value. Now `Sig.Pre` says that no capability meets the window, so that precondition has no
  entry state (`Hatch.hatch_pre_false` in `TypedTests/RV32Io.lean`), the Rust witness search finds none,
  and `safe prove` says `REJECTED [sig] the precondition has no satisfying assignment found`
  (`safe check`, the Rust checker alone, still says `checked`; since unit U15a Rust refuses that `.ann`
  before any checking, as a borrow pinned to one address, and `borrow 1611352064 ↦ bytes[80] ro` gets the
  `[sig]` line). The stack region misses the window too;
  the soundness proof uses that the stack slots are not havoced.
- `HwStep` is unchanged and deterministic, and `RV32/Machine.lean` is unchanged. `HwStep.toStep` and
  `Step.toHw` hold as before (the machine's result is the no-havoc choice); `HwIoStep.toStep` says
  every result of `HwIoStep` is a `Step`, and `Exec.hwio_safe`, `hwio_final`, `hwio_terminates` and
  `VerifiedImg.hwio` state the adequacy theorems for the machine with its peripherals.

The blocks of `ioDeny` are those that fetch instructions or start DMA (MSPI0, MSPI1, CACHE, AHB_DMA,
SPI2, PAU) and those of access permissions, interrupts, the watchdog and bus or memory monitoring
(TEE, HP_APM, CPU_APM, LP_TEE, LP_APM, INTMTX, INTPRI, LP_WDT, BUS_MONITOR, MEM_MONITOR,
PSARM_MEM_MONITOR). Unless the tables below say otherwise, each runs from its base in ESP-IDF v6.1.1
`components/soc/esp32c61/register/soc/reg_base.h` to the next base in that file, and CACHE to the end
of the window. That covers any unnamed addresses after a block, so it denies more than the block may
decode: SPI2 runs to SHA's base (`0x8000` bytes), INTMTX to SOC_ETM's (`0x3000`), PAU to HP_SYSTEM's
(`0x2000`; the TRM gives PAU `0x60093000..0x60093FFF` and the next 4 KB as reserved). Denying more only
shrinks what a store may do. The bases were checked against `reg_base.h` (fetched 2026-12-05).

Since unit U18c (decided 2026-12-06, docs/rv32/u18-loaded-ptr-design.md) the table has 24 entries.
The sources are the ESP32-C61 TRM v1.0 (the PDF of sha256
`98bea704a3913c6bc47519a9fa5ad65ec6026fdccdd19943733bca761e96fec4`), table 5.3-2 "Module/Peripheral
Address Mapping" on pp. 208–209, and ESP-IDF v6.1.1 `components/soc/esp32c61/include/modem/reg_base.h`
(MODEM_SYSCON `0x600A9C00`, MODEM_LPCON `0x600AF000`, I2C_ANA_MST `0x600AF800`), `modem_syscon_reg.h`
and `modem_lpcon_reg.h` (the register offsets; `modem_syscon_struct.h` and `modem_lpcon_struct.h`
assert the sizes `0x2c` and `0x50` with `_Static_assert`). The entries U18c added or changed:

| Range | Entry | Why |
| --- | --- | --- |
| `0x6001A000..0x6001AFFF` | PSARM_MEM_MONITOR | TRM table 5.3-2 "Memory Access Monitor 2", not in `reg_base.h`; before U18c it lay in PVT's undenied range. Memory monitoring, the criterion of MEM_MONITOR (TRM: "Memory Access Monitor 1", TCM_MEM_MONITOR). The TRM marks both "not continuous": the 4 KB are the range the table gives. |
| `0x60093000..0x60094FFF` | PAU | `PAU_REGDMA_CONF_REG` (+ `0x0`) has `PAU_START`, which starts the REGDMA backup, and `PAU_REGDMA_LINK_0..3_ADDR_REG` (+ `0xC` to + `0x18`) hold the addresses of its linked lists: a block that starts DMA (`pau_reg.h`). |
| `0x6009A000..0x600A9BFF` | CPU_APM | CPU_APM's 4 KB (TRM) and the reserved addresses up to MODEM_SYSCON. |
| `0x600A9C00..0x600A9C03` | MODEM_SYSCON | TEST_CONF. |
| `0x600A9C08..0x600A9C13` | MODEM_SYSCON_CLK_CONF_FORCE_ON | CLK_CONF_FORCE_ON, CLK_CONF_POWER_ST, MODEM_RST_CONF (+ `0x10`, the resets of the blocks inside the modem). |
| `0x600A9C18..0x600AEFFF` | MODEM_SYSCON_WIFI_BB_CFG | WIFI_BB_CFG, FE_CFG, MEM_RF1_CONF, MEM_RF2_CONF, DATE, and the unnamed bytes to MODEM_LPCON. |
| `0x600AF000..0x600AF003` | MODEM_LPCON | TEST_CONF. |
| `0x600AF010..0x600AF017` | MODEM_LPCON_MODEM_SRC_CLK_CONF | MODEM_SRC_CLK_CONF, MODEM_32K_CLK_CONF. |
| `0x600AF01C..0x600AF7FF` | MODEM_LPCON_CLK_CONF_FORCE_ON | CLK_CONF_FORCE_ON, CLK_CONF_POWER_ST, RST_CONF (+ `0x24`, resets), TICK_CONF, MEM_CONF, the MEM_ and APB_MEM_SEL registers, DCMEM_VALID_0..3, DATE, and the unnamed bytes to I2C_ANA_MST. |
| `0x600AF800..0x600AFFFF` | I2C_ANA_MST | The master of the analog I2C bus, a block the modem `reg_base.h` names; it stays denied. |

Before U18c one entry denied `0x6009A000..0x600AFFFF`. Between CPU_APM's base and PMU's a store may
now write exactly 24 bytes, the clock registers the `modem_clock` functions write:

- MODEM_SYSCON + `0x4`, CLK_CONF: clock enables and dividers of the modem blocks. Bits 31 and 21 are
  CLK_DATA_DUMP_EN and CLK_DATA_DUMP_MUX; `modem_clock_data_dump_configure` writes them. Their names say
  they are a clock enable and a clock mux, and they are treated as clock bits; the headers do not say
  more about the data dump.
- MODEM_SYSCON + `0x14`, CLK_CONF1: clock enables of the Wi-Fi, BLE and front-end blocks.
- MODEM_LPCON + `0x4` to + `0xF`: LP_TIMER_CONF, COEX_LP_CLK_CONF and WIFI_LP_CLK_CONF, the low-power
  clock source selects and dividers.
- MODEM_LPCON + `0x18`, CLK_CONF: clock enables of the low-power modem blocks.

Everything else in the span stays denied: the reset registers (SYSCON + `0x10`, LPCON + `0x24`),
which are the reset criterion of the table, and every register whose effect the headers do not
describe beyond its name (TEST_CONF, the FORCE_ON and POWER_ST registers, the MEM_ registers,
APB_MEM_SEL, DCMEM_VALID). The TRM lists `0x6009B000..0x600AFFFF` as reserved; it describes no
register of MODEM_SYSCON or MODEM_LPCON. The allowed words rest on the ESP-IDF headers and on how
ESP-IDF's `modem_clock` driver uses them, not on the TRM.

Since unit U21a (decided 2026-12-08, docs/rv32/u21-periph-rest-design.md, options (a1), (a2) and
(a3)) the table has 29 entries: five words a store may write are cut out of MSPI0, INTPRI and CACHE,
each split into the ranges before and after them. The register offsets are those of ESP-IDF v6.1.1
`components/soc/esp32c61/register/soc/spi_mem_c_reg.h`, `intpri_reg.h` and `cache_reg.h`; a denied
range is named by its first register, and MSPI0 + `0x390` to + `0x3EF`, which has no register, by the
first one after it.

| Range | Entry | Why |
| --- | --- | --- |
| `0x60002000..0x60002343` | MSPI0 | The flash controller's registers up to XTS_LINESIZE (+ `0x340`). |
| `0x60002344..0x60002347` | (open) XTS_DESTINATION | The memory type of a manual encryption, 0 for flash (TRM v1.0 register 24.3). A setting of manual encryption only; the automatic decryption of instruction fetch does not use it (TRM 24.3). |
| `0x60002348..0x60002353` | MSPI0_XTS_PHYSICAL_ADDRESS | XTS_PHYSICAL_ADDRESS, XTS_TRIGGER, XTS_RELEASE (+ `0x350`: hands the ciphertext to SPI1, whose next write puts it in flash; TRM 24.4.5 step 6). |
| `0x60002354..0x60002357` | (open) XTS_DESTROY | 1 destroys the result of a manual encryption (TRM register 24.9, step 8 of 24.4.5). It clears internal state and writes no memory. |
| `0x60002358..0x6000238B` | MSPI0_XTS_STATE | XTS_STATE, XTS_DATE, MMU_ITEM_CONTENT (+ `0x37C`, changes the mapping of flash and external RAM), MMU_ITEM_INDEX (+ `0x380`), MMU_POWER_CTRL, DPA_CTRL. |
| `0x6000238C..0x6000238F` | (open) XTS_PSEUDO_ROUND_CONF | The pseudo-rounds of XTS-AES (TRM register 24.6). TRM 24.6.2: "The operations in the pseudo-round do not affect the original XTS-AES operation results"; only the time changes. |
| `0x60002390..0x60002FFF` | MSPI0_REGISTERRND_ECO_HIGH | REGISTERRND_ECO_HIGH (+ `0x3F0`), REGISTERRND_ECO_LOW, DATE, and the unnamed bytes around them. |
| `0x600C5000..0x600C508F` | INTPRI | The bytes before the first register `intpri_reg.h` names. |
| `0x600C5090..0x600C5093` | (open) CPU_INTR_FROM_CPU_0 | 1 raises the software interrupt FROM_CPU_0, 0 clears it (TRM v1.0 register 10.63). ESP-IDF installs `esp_crosscore_isr` on it (`crosscore_int.c`). Allowed under IO-4 below. |
| `0x600C5094..0x600C7FFF` | INTPRI_CPU_INTR_FROM_CPU_1 | FROM_CPU_1 to FROM_CPU_3, DATE, and the unnamed bytes to CACHE. |
| `0x600C8000..0x600C816B` | CACHE | The cache's registers up to L1_CACHE_ACS_FAIL_INT_ENA (+ `0x168`). |
| `0x600C816C..0x600C816F` | (open) L1_CACHE_ACS_FAIL_INT_CLR | A write-to-clear register: a 1 in bit 4 clears the cache access error interrupt (`cache_reg.h`). It raises no interrupt and does not change how the cache works. The header defines bit 4 only; ESP-IDF writes `0x1F` (`cache_ll_l1_clear_access_error_intr`), and the other bits are taken to do nothing, which no source states. |
| `0x600C8170..0x600CFFFF` | CACHE_L1_CACHE_ACS_FAIL_INT_RAW | The rest of CACHE, to the end of the window. |

The XTS_AES registers share MSPI0's addresses (TRM table 5.3-2, note 1). Every other register of
these blocks stays denied, among them XTS_RELEASE, MMU_ITEM_INDEX and MMU_ITEM_CONTENT, which the
design measured no function to need now or found to change instruction fetch (IO-1). The three XTS
words and the CACHE word rest on the TRM and the headers as cited; the TRM describes no register of
CACHE, so the CACHE word rests on `cache_reg.h` alone.

Assumptions (not part of a theorem; the names are those of the design):

- IO-1 (effect on memory): an access a function makes to the window does not change memory outside
  the window during the call. It starts no DMA, does not change how instructions are fetched (cache,
  MMU, flash controller) and does not change memory the function holds. The deny-list removes from
  the theorem the blocks for which this is known to fail; for the others it is assumed. A read with a
  side effect (popping a FIFO, a bit cleared on read) changes only the window, which the havoc covers.
- IO-2 (no fault): an access the theorem allows does not raise a bus error or an exception: the
  address is implemented, the access permission (APM) allows it in the mode ESP-IDF runs in, and the
  register takes a 4-byte access. This is the window's counterpart of "every address of a capability
  is RAM the hart may access". For the modem clock registers a store may write (unit U18c), and for
  every read in MODEM_SYSCON and MODEM_LPCON, there is less behind it: no source we found states what
  a load or a store to these words does while the modem power domain is off, and the TRM lists the
  range as reserved. IO-2 for them rests only on the ESP-IDF headers and on the driver's use of them.
- IO-3 (no stop): a write the function makes does not reset the chip, stop the CPU or put it to sleep
  during the call. `Meets` says the function returns; a write that breaks this has runs on the board
  that do not return. PMU and LP_AON are written by functions the design counted and are not denied.
- IO-4 (unit U21a, the cross-core interrupt): the interrupt a function raises by writing 1 to
  INTPRI's CPU_INTR_FROM_CPU_0 runs a handler that returns. ESP-IDF's handler `esp_crosscore_isr`
  reads the reasons from the global variable `reason`: for `REASON_YIELD` it switches tasks and
  returns after other tasks have run, for `REASON_PRINT_BACKTRACE` it prints a backtrace, and for
  `REASON_TWDT_ABORT` it calls `task_wdt_timeout_abort`, which does not return. The reasons are in a
  global variable, arbitrary after every step, so no signature can exclude the last; in the fixture
  firmware the only caller of `esp_crosscore_int_send` found is `esp_crosscore_int_send_yield`
  (`REASON_YIELD`), called only from `vPortYield` (by disassembly; no call through a register was
  followed). What the other tasks and handlers do meanwhile is what the interrupt assumption and the
  exclusivity of borrows already cover. Like CSR-3 this is an assumption about the whole program,
  outside the theorem; when it fails, a run on the chip may not return though `Meets` says it does.
- Interrupts a write raises are covered by the interrupt assumption below (handlers write only below
  the current sp and to memory the function holds no permission for, and restore every register); a
  handler that writes a peripheral register is covered by the havoc.
- The theorem does not say which blocks a function touches; IO-1 to IO-4 are judged from the code
  or the Rust output (outside the trust).

Not in U14a: the checker had no rule for the window. Since U14b it accepts a `lw` whose address it
shows to be a 4-aligned word of the window (`Fn.ioLoadOk`), and gives the register a fresh unknown
word. Since U14c it accepts a `sw` whose address it shows to be a 4-aligned word of the window
apart from every block of `ioDeny` (`Fn.ioStoreOk`, the table this theorem states), and records
nothing; a store into a block of `ioDeny` is `[store]`. Since U14d the `--assume` screen and
`coverage.py` use the window too (the screen refuses only an access at a constant address the model
has no step for, or a read of the window in a loop), and `safe check` and `safe prove` report the
blocks each function reads and writes (`; peripheral reads EFUSE0`, `peripherals` in the row and the
ledger), by the names of `reg_base.h` (since U18c, a range of a modem block by its first register,
`; peripheral writes MODEM_SYSCON_CLK_CONF1`, and since U21a a range of MSPI0, INTPRI or CACHE
around a word U21a opened, `; peripheral writes CACHE_L1_CACHE_ACS_FAIL_INT_CLR`): a report of the Rust checker, which this theorem does not state. A value read from the window that
decides a path to a function that never returns, and a loop that polls a status bit, are not covered
(the design's question 7: recorded, not modelled).

### Global variables (unit U15a, decided 2026-12-05)

A global variable is memory that other agents write: the tick interrupt writes `xTickCount` between any
two instructions of `xTaskGetTickCount`. The design and the choices are docs/rv32/u15-globals-design.md
(questions 1 to 7, the recommended answers, approved 2026-12-05; U15a is question 2 (h1), 5 (a), 6 (a)
and 7 (a)). A global is named by a borrow whose base and length are numbers, a constant range; the
`.ann` line `global SYM ro|rw` writes one from the symbol (below). The definitions:

```lean
-- RV32/Sem.lean
def Cap.constRange (c : Typed.Cap) : Bool :=
  c.guard == .tt && match c.kind with
    | .bytes b => b.base.terms.isEmpty && b.len.terms.isEmpty
    | .token _ => false
def Sig.sharedRegions (σ : Sig) (ι : Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter Cap.constRange).flatMap (Cap.regions ι F)
-- Sig.spec: shared a _ := sharedRegions σ a.1 a.2
-- RV32/Spec.lean: Spec.shared, and Spec.perm's sh := sp.shared a s
-- RV32/Step.lean
structure Perm where
  rd : List Region
  wr : List Region
  stk : Region
  sh : List Region := []
def Perm.shMem (P : Perm) (x : Word) : Prop := ∃ r ∈ P.sh, r.mem x
def Perm.writable (P : Perm) (x : Word) : Prop :=
  (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x ∨ ioMem x ∨ P.shMem x
-- Perm.Havoc.mem: ... → ¬ ioMem x → ¬ P.shMem x → s'.mem x = s₁.mem x
inductive HwEnvStep (sh : List Region) : State → State → Prop
  | step {s s₁ s' : State} :
      HwStep s s₁ → s'.regs = s₁.regs → s'.pc = s₁.pc →
      (∀ x, ¬ ioMem x → (¬ ∃ r ∈ sh, r.mem x) → s'.mem x = s₁.mem x) → HwEnvStep sh s s'
```

What this says.

- A constant range is still a capability: the function may read it, and write it when it is `rw`, and
  touch nothing else. A borrow over a parameter (a caller's buffer) is not shared and keeps the meaning
  of unit U7 (exclusive, under the environment assumption below).
- After every step every byte of a constant range may hold any value. A read of a global is a value
  another task, an interrupt handler or a DMA transfer may have written since the step before, two reads
  may differ, and a value the function stored there may be gone. The theorem covers the runs in which
  the tick interrupt writes `xTickCount` mid-function; there is no assumption that nothing else writes a
  global (the assumption G-1 of the design is not made). `TypedTests/RV32Global.lean`
  (`Twice.twice_not_meets`) shows a function that reads `xTickCount` twice and loads from address 0 when
  the two values differ: it does not meet its signature (before U15a the two reads agreed and it did).
- The frame (`Step.frame`, `VerifiedImg.frame`): `Perm.writable` holds the constant ranges, the
  read-only ones included, so the frame states that globals may change during the call. `Protected` asks
  that no constant range, read-only or not, is a code byte; the witness of `pre_sat` checks it
  (`Fn.satOkIn`).
- A call from a function with globals to one with fewer (`charge_pump_init`, with
  `pvt_pump_enable_flag`, calls `efuse_hal_blk_version`, with none): a step of the caller inside the
  callee may change the caller's globals, which a step of the callee does not. `Reach.widen`
  (`RV32/Call.lean`) proves that a run under a permission is a run under the same permission with more
  shared regions, if the added bytes are not in its ranges, its stack region or the window: the two
  runs keep the same registers and pc, and the same memory outside the added bytes (instructions are
  fetched from the image and `exec` reads only the bytes the permission allows). `VerifiedImg.call_widen`
  composes the call with it; the call and tail-call rules (`Sound/Call.lean`, `Sound/Tail.lean`) use it.
  The added bytes are the caller's globals that are not the callee's, which miss the callee's
  ranges (each of them is one of the callee's globals, unit U15b), its stack region (inside the
  caller's, which every capability misses) and the window.
- (Unit U15b, 2026-12-05) A callee may borrow global variables: `calleeSigOk` (`RV32/Check.lean`)
  accepts a callee whose only capabilities are constant ranges without fields, not on the heap, at
  least one byte long and inside the address space (`globCap`), pairwise apart where one of them is
  `rw` (`globSep`, decided on the numbers). The caller must cover each of them (`Fn.coverOk`, at a call
  and at a tail call): one constant-range capability of the caller holds the callee's whole range, and
  is `rw` if the callee's is (`coversCap`; `rw` covers `ro`). A caller's buffer over a parameter or its
  stack never covers a callee's global. Soundness (`Sound/Call.lean`): the callee's permission nests in
  the caller's (`nest_glob`: each callee range inside a caller range, writable inside writable, the
  callee's shared bytes among the caller's), every callee range is a callee shared region
  (`callee_range_sh`), so `VerifiedImg.call_widen` adds no byte the callee may read, and every byte the
  callee may write besides its stack is one the caller already treats as shared, so the caller's stack
  slots survive the call as before. The callee's precondition holds at the call: its ranges are valid
  and separated by their numbers (`callee_sep`) and, being caller's globals, miss both stack regions
  and the window (`callee_pre`). The theorem statement, the trusted base and the text the audit pins
  are unchanged. An assumed callee (`--assume`) is checked by the same rule; its hypothesis `hA` then
  says the callee meets a signature with its globals. Refused with `[call]` and status 1: a callee
  global the caller does not hold, holds `ro` for a callee `rw`, or holds only in part (or across two
  of its globals), and a callee whose globals overlap while one is `rw`.
- (Unit U22a, 2026-12-08, docs/rv32/u22-callee-cap-design.md (L1)) Lending a range. A callee may also
  borrow a range over its parameters, unguarded, without fields, not on the heap and not a constant
  range (`lendCap`, `RV32/Check.lean`). At a call or a tail call `Fn.lendOk` (which replaces
  `Fn.coverOk`) asks, of each such range with the callee's parameters instantiated by the caller's
  values: one borrow of the caller that is not a constant range holds it, `rw` for a callee `rw`
  (`Fn.lendsFrom`), and it is apart from every constant range of the caller (`Fn.missesGlobs`); and of
  every two borrows of the callee, one of them `rw`, that they are apart (`Fn.lendSep`; for two
  globals `globApart` on the numbers, as `globSep` did in `calleeSigOk`, which no longer has it).
  Soundness (`Sound/Call.lean`, `LendCtx`): a lent range lies in a caller range, so (by `Sig.Pre`) it
  misses the caller's stack region and the window, and it misses the caller's globals; each callee
  range thus lies inside a caller range of the same or a stronger mode, so the callee's permission
  nests in the caller's (`LendCtx.nest`), the bytes `VerifiedImg.call_widen` adds as shared are none
  the callee may read, the callee's precondition holds (its ranges valid and separated), and of the
  caller's stack region the callee may write only its own (`LendCtx.enter`), so the slots survive the
  call. `globSep`, `Fn.coverOk`, `nest_glob`, `callee_range_sh`, `callee_sep` and `callee_pre` named
  above are gone: `LendCtx` proves what they proved for globals as its global case. A range lent `rw`
  holds whatever the callee left in it; the checker records no contents of a borrowed range, so the
  type after the call is unchanged. The theorem statement, `Spec`, `Step`, `Sem`, `Stop`, the shared
  `Typed`, the trusted base and the text the audit pins are unchanged. Not lent: a constant range
  (design question 3), the caller's stack (until unit U22c, below), a `rw` range with fields (unit
  U22b, next item), and any range to an assumed callee: the Rust
  side refuses an `--assume` callee whose signature borrows anything but global variables (design
  question 5: its contract is about its real bytes, and the screen sees only constant addresses), a
  policy outside the theorem, which for an assumed callee would hold with the same rule. A limit of
  the facts: two ranges lent from two different borrows of the caller, one of them `rw`, are apart
  only if the caller's entry constraint says so (`Fn.globFacts` does not contain `Separated`), and a
  caller with a global that lends a range needs an entry constraint that keeps them apart.
- (Unit U22b, 2026-12-08, docs/rv32/u22-callee-cap-design.md (L2)) Lending fields. A range lent `ro`
  may have word fields (`lendCap`; exit fields none or the entry ones). A callee parameter that no
  `in` register gives is the caller's field at the address of a field of the callee whose type is
  that parameter (`Fn.fieldInst`, untrusted; `Fn.callInst` now lives in `Fn`). `Fn.lendOk` asks
  for the field-preserving case (see U127 below), of each lent range: if `rw`, that it misses the 4 bytes of every field of the caller
  (`Fn.missesFields`); and that each field of the callee lies inside the range, is 4-aligned, and is
  a field of the caller at the same address whose type is equal modulo 2^32 (`Fn.fieldsLent`).
  `fieldless` (U18a, a function with fields makes no call) is gone. Soundness (`Sound/Call.lean`):
  the caller's fields hold in the state the call instruction makes, since only the window and the
  shared bytes changed and the fields miss both (`FieldsClear`), so the callee's fields hold on entry
  (`LendCtx.callee_fields`); and the callee writes none of the caller's field bytes
  (`LendCtx.fields_kept`: its `rw` lent ranges miss them, its globals and the window are bytes the
  fields miss, its stack lies in the caller's stack region), so `Holds.fields` holds when it returns,
  at a call and at a tail call (for the exit fields). The theorem statement, `Spec`, `Step`, `Sem`,
  `Stop`, the shared `Typed`, the trusted base and the text the audit pins are unchanged. A callee's
  FIELD-1 for a lent range is the caller's FIELD-1 for the same bytes over a shorter time.
- (Unit U22c, 2026-12-08, docs/rv32/u22-callee-cap-design.md (L3)) Lending the stack. At a call (not
  a tail call) a range of the callee may also be a range of the caller's stack: read at the call, it
  is `[sp0 + c, sp0 + c + n)` with `n` a number, the current sp `sp0 + d` and `-stack ≤ d ≤ c`,
  `c + n ≤ 0` (`Fn.stackRange`, numbers only); each field of the callee is a word of the range at a
  4-aligned offset whose slot has the field's type modulo 2^32 (`Fn.stackFieldsLent`), and a callee
  parameter that no `in` register carries may be taken from such a slot (`Fn.fieldInst`). After the
  call the slots a range lent `rw` from the stack meets are dropped (`Fn.keptSlot`). `Fn.lendOk` has
  the argument branch of U22a and U22b or this one (`stk`: true at a call, false at a tail call,
  whose frame is gone at the jump). Soundness (`Sound/Nest.lean`, `Sound/Call.lean`): a byte lent
  from the stack is not in a range of the caller, so the callee's permission nests in the caller's as
  `Perm.NestAt` says, a variant of `Perm.Nest` (`RV32/Call.lean`) where each range of the callee lies
  inside a range of the caller or in the caller's stack region at or above the top of the callee's
  stack region (the sp at the call). Every sp the callee may set is at most that top (its `spOk`), so
  an access the callee may make is one the caller may make at that sp (`Perm.stackAt`); the sp bounds
  and the bytes an sp change moves read only the stack regions, so `Nest.lost_rev` and the rest apply
  to the stack part (`NestAt.stk`); `Step.nestAt_up`, `Reach.bindAt` and
  `VerifiedImgStop.call_widenAt` are `Step.nest_up`, `Reach.bind` and `VerifiedImgStop.call_widen`
  with it. The lent bytes miss the window, the shared bytes and the fields (the stack region does,
  `Sig.Pre`, `FieldsClear`) and the callee's stack region (they are at or above its top), so the
  callee's precondition holds; of the caller's stack region the callee may write its own and the
  ranges lent `rw` (`LendCtx.enter`), which the kept slots miss. The theorem statement, `Spec`, `Step`,
  `Sem`, `Stop`, the shared `Typed`, the trusted base and the text the audit pins are unchanged. The
  environment assumption for the lent bytes is LEND-1 below; the Rust side also refuses to lend the
  stack to a callee that may keep the address (LEND-1, a heuristic outside the theorem).
- (Unit U15c, 2026-12-05, question 3 (a)) A global addressed from `gp` (`addi a0, gp, -580`): the
  signature says what `gp` holds, `in gp: int(1082161924)`, the `.ann` writing `in gp: int(__global_pointer$)`
  for the address of that linker symbol in the ELF. That is a conjunct of the precondition (`RegsHave`
  in `Sig.Pre`), read in `fn.sig`; `Entry`, `Spec`, `Sem` and the rest of the trusted base are unchanged.
  The checker reads the `in` clause of a kept register (`ra`, `sp`, `gp`, `tp`, `s0` to `s11`) as facts
  about the variable of its entry value (`Fn.keptInFacts`, part of `Fn.globFacts`, `RV32/Check.lean`:
  `x ≡ e (mod 2^32)` and `0 ≤ x < 2^32`), and gives the register that variable (`initTy`). No
  instruction of a checked function writes `gp` (decided 2026-12-05): a register write, a load or an
  `auipc` into `gp` is refused with `[gp]` and status 1 (`Effect.writesGp`, refused by `Fn.succs`), even
  one that puts the value back before the return, and `jal`/`jalr` into `gp` is `[profile]` as before.
  So `gp` holds its entry value at every instruction, not only at the return, and a gp-relative address
  is a known number. The reason is ESP-IDF's interrupt entry: it does not set `gp`, and a handler
  addresses globals from it, so an interrupt while a function had changed `gp` would run its handler
  with wrong addresses. A dead point (U11) is never reached and its instruction is not checked, as for
  every rule. That `gp` is never written is a property of the checker, read in `Effect.writesGp` and
  `Fn.succs` (`RV32/Check.lean`) together with the kernel's check that `Fn.check` accepts the code: no
  theorem states it, and `Meets` speaks of `gp` only at the return. `init_holds` (`RV32/Sound/Entry.lean`) shows the
  facts at the entry from `RegsHave`. A callee's `in gp` is an `in` register like any other: at a call,
  a tail call and a call to an assumed callee, the caller's `gp` must have that value, which only the
  caller's own `in gp` says (its `gp` is otherwise its unknown entry value). Refused with `[call]` and
  status 1: a caller without `in gp`, or with another value. The witness of `pre_sat` sets `gp` to the
  clause's value (`Wit.state` gives every `in` register its expression). Whether ESP-IDF's callers meet
  the precondition is read, not proved: ESP-IDF v6.1.1 sets `gp` to `__global_pointer$` at start-up
  (`call_start_cpu0`), gives every task's first frame the same value (`port.c`), and its interrupt entry
  and exit do not change it (`vectors.S`); the only instructions of the fixture ELF that write `gp` are
  those, and the restores of a saved `gp` after a panic and after sleep (docs/rv32/u15-globals-design.md,
  "`gp` と `tp`"). An assumed callee (`--assume`) is not checked, so that it does not write `gp` is not
  shown: its `Meets` gives back `gp` at the return and says nothing of the instructions between. Since
  unit U15d the screen of its bytes refuses a reachable instruction that writes `gp` (as `[gp]` does,
  a register write, a load or an `auipc` into it); the screen is a heuristic, not part of the theorem.
- `HwStep` is unchanged and deterministic. `HwEnvStep.toStep` says every result of `HwEnvStep P.sh` is a
  `Step` under `P`, and `Exec.hwenv_safe`, `hwenv_final`, `hwenv_terminates` and `VerifiedImg.hwenv`
  state the adequacy theorems for the machine with its peripherals and the other agents.
- `global SYM ro|rw` (`crates/nocompiler-typed/src/rv32/ann.rs`, `nocompiler_rv::rv32_elf::object`)
  is not trusted: it replaces the line with `borrow ADDR ↦ bytes[SIZE] ro|rw`, the value and size of the
  one `STT_OBJECT` symbol of that name, and the module states the numbers in `fn.sig`. It refuses a
  missing or repeated symbol, size 0, a symbol that is not an object or not inside an allocated section,
  and `rw` on an object whose section has no `SHF_WRITE` (a store to flash does not change it). The
  ROM image's objects follow their own rule, by address (unit U17b, below). Which
  memory the numbers are is read from the ELF, not from the theorem. Rust also refuses (as an
  annotation, status 3) a borrow whose base the entry constraint fixes to one address, and a numeric
  base with a length that is not a number (`borrow t ↦ bytes[6] ro` with `where t = 1107369612`): such a
  borrow names a global as an exclusive range, which (h1) does not make shared. This prevents a misuse;
  it is not a soundness fix, since the theorem for it holds under U7's assumption below. A borrow whose
  base the constraint leaves to a few values is not refused.

The ROM's objects (unit U17b, 2026-12-06, question 7 (a′) of docs/rv32/u17-rom-design.md). With
`--rom`, `global SYM ro|rw` may name an object of the ROM image (`rom::Rom::global`): exactly one
`STT_OBJECT` symbol of that name with a nonzero size, inside its section, whose bytes are all in one
of two places. Which, and whether `rw` is allowed, is decided by the address; the ROM image's section
flags are not read for it, since they do not say what the memory is (its `.data_*` sections, such as
`.data_ets_delay` with `s_ticks_per_us`, have `SHF_WRITE` but not `SHF_ALLOC`; its
`.rodata.interface` in the mask ROM has `SHF_WRITE`).

| Place | Range | Mode | Why |
| --- | --- | --- | --- |
| The ROM's data, reserved | `0x4084F5C8..0x40850000` | `ro` or `rw` | ESP-IDF keeps it for the ROM after start-up (`dram0_rtos_reserved_start` of the ROM's layout table, the ROM image's `_dram0_rtos_reserved_start`; `memory_layout_utils.c`). `s_ticks_per_us`, written by any task that changes the CPU frequency: (h1) lets every byte change after every step, as for any global |
| The ROM's data, heap side | `0x4084E670..0x4084F5C8` | `ro` | ESP-IDF gives it to the heap after start-up, so a store there would write the heap's data (`g_offset_of_active_bootloader`). A read is an arbitrary word, as for any global; an object with one byte here is on this side |
| The mask ROM, outside its code | `0x40000000..0x40040000`, a section without `SHF_EXECINSTR` | `ro` | No store changes it (`__clz_tab` in `.rodata`, the pointers of `.rodata.interface`). Its bytes are not read: under (h1) a read is an arbitrary word |

Anything else of the ROM image is refused (`g_shared_buffers` in `.bss_shared_bufs`, `.stack_pro`,
`.eh_frame`), as is `rw` where only `ro` is allowed (status 3, with the reason). The theorem is
unchanged: it states the numbers of the range, as for a firmware object, and which memory they are
is read from the two ELF files, not from the theorem. After start-up a heap-side ROM object may share
its address with a buffer the heap gave out, a task stack among them; `Sig.Pre` asks that the stack
region misses every capability, so a run whose stack covers the object is not one the theorem speaks
of. That is a real precondition, not a hole. Which image a name is looked up in:

- In a ROM function's `.ann`, the ROM image only: ROM code knows no firmware address.
- In a firmware function's `.ann`, the firmware's object when the firmware has an `STT_OBJECT` of that
  name in a section, as a `--function` name is the firmware's function when it has one; otherwise the
  ROM image's. Both images define `s_intr_handlers` (the firmware's at `0x40808d28`, the ROM's at
  `0x4084f4c8`): `intr_handler_get.ann` names the firmware's, a ROM function's `.ann` the ROM's. The
  firmware's absolute symbols for ROM objects (from ESP-IDF's ROM linker scripts, such as
  `s_tbttstart`) name no bytes of the firmware; if one has the name but another address than the ROM
  object, the name is refused as ambiguous. Without `--rom`, a firmware absolute symbol of the name in
  the ROM's memory gets a message that says to give the ROM image.

A callee's ROM object is covered by its caller like any global (unit U15b): `esp_clk_cpu_freq.ann`
names `s_ticks_per_us ro` for its call to `ets_get_cpu_frequency`. The screen of an assumed callee
reads the ranges of its signature, so a ROM object named by its `global` line is one of them.

Not in U15a to U15c: the report of the globals a function names and the screen of `--assume` (U15d), and `tp`-relative (thread-local) variables. A
global cannot carry fields (a constant range with a field is refused, since its bytes may change after
every step; unit U18a); a value of a global is never a known one.

### Word fields (units U18a and U18b, decided 2026-12-06)

U122 allows an exclusive read-write borrow to overwrite an entry field when all exit field
lists are empty. At the first store whose separation from fields is unproved, the checker
sets `Ty.fieldsDropped`. Every successor retains that flag. Further loads cannot recover any
entry field value, even for a byte or half-word. U124 tracks one replacement word separately.
An aligned four-byte store must target a declared field in an exclusive read-write borrow.
The address and stored expression depend only on entry parameters. The proof uses
`read32_writeLE_self` and shows all four bytes lie in `FieldByte`, outside the stack, peripheral
window and shared ranges. A borrowed store replaces or clears the record. An I/O store clears
it. A stack store preserves it by separation. An edge may discard the record but cannot invent
or modify it. U125 allows calls after field loss only with a saved word. A read-only callee
can rely on its new value after the call step's memory changes have been checked. Returning
forgets that word while keeping the entry fields unavailable.
U133 also permits an ordinary call after field loss without a saved word when the callee
borrows only globals or has no borrows. U134 permits ordinary and tail calls in this
state for byte borrows with empty entry field lists. The checker still verifies each loan
and the exit contract. The callee cannot request any of the forgotten values.
For call preconditions, `LendCtx.stackArgFacts_holds` uses the caller's entry permission
to separate each nonempty, fixed-size argument loan from its stack.
U127 and U131 permit an ordinary or tail call to lend a field word from an exclusive `rw` range when
all exit field lists are empty. `Fn.callDrops` flags a non-stack `rw` loan whose separation
from the fields cannot be proved. The callee may require entry words on a writable range
only with empty exit fields. Each word must be within the loan, aligned and match the value
held by the caller (`LendCtx.callee_fields`).
The checks for permissions, disjoint loans, shared bytes and the callee's entry still apply.
On return `afterCall` clears the saved word and sets `fieldsDropped` on this path.
`afterCall_holds` requires the field frame proof only when the result retains the fields.
A tail call checks the caller’s exit with the same flag and cannot lend stack slots. Registers loaded before a store retain their values. FIELD-1 still excludes interference.
The preservation argument below applies before the flag is set.

A borrowed range over parameters may carry word fields, preserved by default. The
design and the choices are docs/rv32/u18-loaded-ptr-design.md (questions 1 to 10, the recommended
answers, approved 2026-12-06; (a1) "frozen fields"). `borrow p ↦ bytes[4] ro {0: int(0x600B0000)}`
says that the 4-byte word at `p` is `0x600B0000` on entry; the definitions of `Meets`, `Cap.valid`
and `Cap.Field.holds` (`RV32/Sem.lean`, `Typed/Lang.lean`) are unchanged, and the precondition now
reads memory through them. The checker (`RV32/Check.lean`, mirrored in Rust) adds where each field
lies to the global facts (`off + 4 ≤ len`, `4 ∣ base + off`), gives a `lw` at a field's address the
field's value (`fieldTy`), by default refuses a store that may touch a field's bytes (`storeOk`), a field whose
bytes may meet a constant range (`fieldsOk`), a field on a constant range, exit fields other than
the entry ones (`borrowOk`), and, until unit U22b, any call or tail call from a function whose
signature has fields (`fieldless`; a field-preserving call lends no `rw` range that meets a field, and a
callee's `ro` range may have fields, "Lending fields" above). The soundness proof carries the
fields through every step that preserves them (`Holds.fields`, `RV32/Sound/Field.lean`): the function's own stores miss
them, the window, the stack region and the constant ranges, the only bytes that change otherwise,
do not hold them (`Sig.Pre` and `fieldsOk`).

What the theorem says is unchanged in form: a run from an entry state whose memory holds the fields
writes only what the signature allows. That other agents do not write the borrowed range while the
function runs is the environment assumption FIELD-1 below, which since U18b carries safety: a task,
an interrupt handler or a DMA transfer that rewrote a field would make the function follow a pointer
the theorem did not assume. Nothing checks how the outermost caller sets a field: since unit U22b
a callee's fields are checked at each call against the caller's (`Fn.fieldsLent`), but the fields
of the function a closed set starts from are the annotation's claim. `pmu_hal_hp_set_*.ann`,
`spi_flash_hal_check_status.ann`, `spi_flash_hal_gpspi_check_status.ann` and (unit U22b)
`esp_task_wdt_impl_*.ann`, `wdt_hal_*.ann` and `modem_clock_modem_*_fe_configure.ann` in
`tests/rv32/fixtures/` use fields; the value of a HAL context's pointer is the annotation's claim,
not read from the firmware's initialization.

### CSR instructions (unit U19a, decided 2026-12-07)

The control and status registers are in the model since unit U19a. The design and the choices are
docs/rv32/u19-zicsr-design.md (questions 1 to 11, the recommended answers, approved 2026-12-07:
(b) reads of a table and writes of `mintthresh`, (s1) a CSR table in the state that every step
leaves arbitrary, all 4096 CSR numbers decoded). The definitions:

```lean
-- RV32/Isa.lean
inductive CsrOp | rw | rs | rc
inductive CsrSrc | reg (rs1 : Reg) | imm (uimm : BitVec 5)
inductive Instr
  ...
  | csr (op : CsrOp) (rd : Reg) (src : CsrSrc) (c : BitVec 12)

def CsrOp.writes : CsrOp → CsrSrc → Bool
  | .rw, _ => true
  | _, .reg rs1 => rs1.val != 0
  | _, .imm u => u != 0
def CsrOp.reads : CsrOp → Reg → Bool
  | .rw, rd => rd.val != 0
  | _, _ => true

-- RV32/Machine.lean
structure State where
  regs : Reg → Word
  pc : Word
  mem : Word → Byte
  csr : BitVec 12 → Word := fun _ => 0

  | .csr op rd src c =>                                             -- a case of exec
    let old := s.csr c
    let v := match src with | .reg r => s.reg r | .imm u => u.setWidth 32
    let new := match op with | .rw => v | .rs => old ||| v | .rc => old &&& ~~~v
    let s' := if op.writes src then s.setCsr c new else s
    some ((s'.setReg rd old).setPc next)

-- RV32/Step.lean
def csrRead : List (BitVec 12) := [0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1, 0xB00]
  -- cycle, mhartid, mstatus, mtvec, mintthresh, mintstatus, mcycle (unit U23c)
def csrWrite : List (BitVec 12) := [0x347]                          -- mintthresh

  | .csr op rd src c, _ =>                                          -- a case of InstrOk
      (op.reads rd = true → c ∈ csrRead) ∧ (op.writes src = true → c ∈ csrWrite)
```

`decode` gives the six Zicsr instructions for opcode `0x73` with funct3 1 to 3 (register source)
and 5 to 7 (immediate source), whatever the CSR number; funct3 0 and 4 (ECALL, EBREAK, MRET, WFI,
the Zimop space) do not decode. Whether an instruction reads or writes its CSR is read from the
encoding, as the manual says (unprivileged ISA manual, tag riscv-isa-release-bbc8ddc-2026-12-02,
`src/unpriv/zicsr.adoc`: norm:csrrs_csrrc_rs1_x0, norm:csrrsi_csrrci_uimm_zero,
norm:csrrwi_rd_x0): `csrrs` with `rs1 ≠ x0` is a write even when `rs1` holds 0, `csrrs` and `csrrc`
always read, `csrrw` with `rd = x0` does not. `InstrOk` therefore does not depend on the state.

What a run may assume of a CSR is what `Step` gives. `Perm.Havoc` (and `HwIoStep`, `HwEnvStep`)
constrains the registers, the pc and memory only, so its text is unchanged and its meaning is wider:
after every step every CSR may hold any value. A read of a CSR is an arbitrary word, two reads of one
CSR may differ (`cycle` counts, an interrupt handler writes `mepc` and `mcause`, the hardware sets
status bits), and a write is not read back. `HwStep` is deterministic: it keeps a CSR's value like a
register's, and since `Step` allows every CSR value afterwards, the machine's result is still among
those `Step` allows (`HwStep.toStep`, the no-havoc choice). The statements of the adequacy theorems
(`Exec.hw_*`, `hwio_*`, `hwenv_*`, `VerifiedImg.hw`, `hwio`, `hwenv`) are unchanged; their proofs
follow the new field. `Sig.Pre` says nothing of the CSRs, so the entry state's CSRs are arbitrary and
the witness of `pre_sat` keeps the default, 0. The model gives no CSR value any meaning: the
interrupt threshold does not decide when an interrupt may come, since the theorems already let one
come between any two instructions, and a property that holds only inside a critical section
(atomicity) is not provable.

`exec` gives every decoded CSR instruction a result, also those the hardware traps on: an access to
a CSR number the hart does not implement, a write to a read-only CSR (`csrrw x0, cycle, x0`,
`unimp`, is one), and on a build with ESP-TEE any M-mode CSR. Only the tables of `InstrOk` keep a
proved run away from them, so a CSR may be added to a table only when CSR-1 and CSR-2 hold of it.
The tables are what the functions in view need (questions 3 and 4): `csrRead` holds the CSRs they
read, each implemented and readable on the ESP32-C61 (ESP32-C61 TRM v1.0, sha256
`98bea704a3913c6bc47519a9fa5ad65ec6026fdccdd19943733bca761e96fec4`, section 2.5.1 "Register
Summary": `cycle` 0xC00 read-only, the shadow of `mcycle`; `mhartid` 0xF14 read-only; `mstatus`
0x300; `mtvec` 0x305; `mintthresh` 0x347 and `mintstatus` 0xFB1, the CLIC CSRs, register 2.17 and
2.18), and since unit U23c `mcycle` 0xB00, "the lower 32 bits of the machine mode cycle counter"
(register 2.37), which counts clock cycles (privileged ISA manual, same tag,
`src/priv/machine.adoc`, norm:mcycle_op) and which the ROM's `ets_delay_us` reads twice to wait
(docs/rv32/u23-may-loop-design.md, question 8 (c1)). It leaves out `mnxti` (0x345), whose read
claims an interrupt, and `mscratchcsw` and `mscratchcswl` (0x348, 0x349). `csrWrite` holds only `mintthresh`, the CLIC interrupt threshold,
which ESP-IDF v6.1.1 raises to `0x7f` (`CLIC_INT_THRESH(RVHAL_EXCM_LEVEL - 1)`,
`components/riscv/include/riscv/csr_clic.h`) for a critical section and writes back afterwards
(`vPortEnterCritical`, `vPortClearInterruptMaskFromISR`); any value may be written, a raise or a
lowering. Writes to `mstatus`, `mtvec`, `mtvt`, the PMP and PMA CSRs, the trigger CSRs, `mcycle` and
`mhcr` stay outside the table: they change which handler runs, which accesses fault, or what the
privilege of a load is.

The semantics of the CSR instructions are checked by reading against the manual and by the
kernel-checked examples of `TypedTests/RV32.lean` (`csrrw` reads its source before it writes `rd`;
`csrrs rd, c, x0` leaves the CSR alone; `csrrw x0, c, rs1` leaves `rd` alone; the immediate forms
set and clear bits; the tables refuse a write of `mtvec`, a read of `mnxti` and a `csrrs` of `cycle`
with `rs1 ≠ x0`). They are not compared with qemu. The decoding is compared with llvm-mc
(`check-decode.py`'s SYSTEM group, above) and the Rust mirror with Lean (`tests/rv32_decode.rs`).

The checker's rules are not trusted (the soundness theorem is). The checker (`RV32/Check.lean`, and
the Rust checker) accepts a CSR instruction exactly when the CSR clause of `InstrOk` holds of it
(`csrOk`): it reads only a CSR of `csrRead` (unit U19b) and writes only `mintthresh` (unit U19c).
`rd` gets a fresh unknown word, every time, as a read of the peripheral window does, and the value
written is not recorded. The rule is a register write (`Effect.write rd .any`), covered by the lemma
of the other writes (`write_sound`, `RV32/Sound/Rules.lean`): the rule's condition gives `InstrOk`,
and `exec` writes the old CSR value to `rd`, changes no other register and no memory, and changes
no CSR but its own (since unit U19c the lemma's state after the step is the register write with
some CSR table, and `Perm.Havoc.withCsr` says the havoc does not look at the CSRs). `TypedTests/RV32Csr.lean`
shows what the havoc of the CSRs is for: a function that reads `cycle` twice and loads from address
0 when the two values differ does not meet the empty signature (`Twice.twice_not_meets`). Every
other CSR instruction is `[profile]`, and the message names the table it misses; the `--assume`
screen refuses a callee with one, or with a CSR read inside a loop (a loop that waits on a CSR may
never end), unless (unit U23c) the callee's signature is `partial`, whose hypothesis is `MeetsP`.

Assumptions about the hardware and the build (question 5 (a)), none of them part of a theorem:

- CSR-1: the function runs in M-mode, and an access the tables allow does not trap: the CSRs of
  `csrRead` are implemented and readable, and `mintthresh` is writable, on the ESP32-C61 (TRM v1.0,
  section 2.5.1). False on a build with ESP-TEE, where the application runs in U-mode and an M-mode
  CSR access traps. That the fixture's build has no ESP-TEE is inferred from
  `examples/rv32/esp-idf/sdkconfig.defaults`, which has no ESP-TEE item; nothing checks it.
- CSR-2: reading a CSR of `csrRead` has no side effect. It is assumed, not read from the TRM;
  `mnxti`, whose read claims an interrupt, is kept out of the table for this reason. (Unit U23c)
  It covers `mcycle` too: a read of the counter does not change it or anything else. Since every
  CSR may hold any value after every step, the model does not say that `mcycle` counts, so a loop
  that waits on it (`ets_delay_us`) has no measure and is accepted only in a `partial` function,
  whose theorem does not say that it returns ("Results that may not terminate" below).
- CSR-3: lowering `mintthresh` lets in only the interrupts of lines that ESP-IDF enabled after
  installing their handlers, so a lowered threshold does not lead into a handler that does not
  return (the default one panics). The interrupt assumptions above then cover the handlers that
  run. `esp_intr_alloc`'s order of installing and enabling was not read; this is assumed, not
  checked.

Not known (docs/rv32/u19-zicsr-design.md, "分からないこと"): where the TRM puts the threshold in
`mintthresh` (register 2.17 draws TH at bits 31..24, ESP-IDF writes the low 8 bits), which does not
matter here since no value is used; and whether an unimplemented CSR number on the ESP32-C61 traps or
reads 0, which the tables keep out of a proved run.

### Stops (units U20a, U20b and U20c, decided 2026-12-07)

A C `assert` or `abort` on a path a run may take: the function returns as its signature says, or it
stops in a function that never comes back (docs/rv32/u20-noreturn-design.md, option (n2) with question
2 (a)). Unit U20a adds the definitions, beside the current ones (`RV32/Spec.lean`, `RV32/Sem.lean`):

```lean
def Spec.DoneOrStop (sp : Spec α) (stops : List Word) (a : α) (s s' : State) : Prop :=
  sp.Done a s s' ∨ s'.pc ∈ stops

def VerifiedImgStop (c : Code) (D : Dom) (entry : Word) (sp : Spec α) (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.DoneOrStop stops a s) s

def MeetsStop (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) (stops : List Word) : Prop :=
  VerifiedImgStop c D entry (Sig.spec σ T) stops
```

`MeetsStop` says what `Meets` says of a run while it is in the function (it stays in the permission,
never gets stuck, terminates), and that the run ends either as `Meets` says, at the entry `ra` with the
kept registers and the postcondition, or at the entry of one of `stops`. Nothing is said of the state at
a stop, nor of what runs from there. `Spec.Done`, `VerifiedImg` and `Meets` are unchanged, so every
current result states the same `Meets` with the same text, and the text the audit pins is the same.

Proved, not trusted (`RV32/Stop.lean`): with no stops a result with stops is the plain one
(`VerifiedImgStop.nil_iff`, `MeetsStop.nil_iff`); more stops weaken a result (`VerifiedImgStop.mono`,
`MeetsStop.mono`: stops `S` give any `S'` with `S ⊆ S'`), and a plain result is a result with any stops
(`VerifiedImg.toStop`, `Meets.toStop`); the memory frame (`VerifiedImgStop.frame`) and the machine-level
theorems (`VerifiedImgStop.hw`, `hwio`, `hwenv`: leaving `D`, the machine is at the entry `ra` as `Done`
says or at a stop). `TypedTests/RV32Stop.lean` proves by hand that `c.jal stop` meets the empty
signature with `[stop]` and does not meet it without (its run leaves the code at `stop`, not at `ra`).

The stop disjunct is about the pc only. A run that reaches a stop address counts as stopped whatever
its state, and so would a return to an entry `ra` that happens to equal a stop address (the theorem then
says nothing more of that return). ABORT-1 below is what makes this reading right: from a stop, the
function's code does not run again.

Since unit U20b the checker accepts a call or a jump to a stop at a live point, and a function that
makes one gets a `MeetsStop` result. As decided (questions 3, 6 and 9):

- The stop table is the firmware's `abort` and `__assert_func` (`0x40803fc0` and `0x40804036` in
  `tests/rv32/fixtures/esp32c61.elf`), looked up by name among the ELF's `STT_FUNC` symbols
  (`rv32::STOPS`, `rv32::stop_table`), not the ROM functions of the same names. A name with no symbol
  gives no stop; a name with two or more is refused. A stop cannot be a function of the set or an
  assumed callee. The table is in the Rust front end, so it is not trusted: what the theorem states is
  the list in the module, which the reader reads by address.
- `Fn.stops` (`RV32/Check.lean`) is the record's list. `Fn.stopOk` accepts `jal`/`jalr` with `rd`
  `x0` or `ra` whose target (the same `callTarget` as a call) is in `stops`, even, and outside
  `fullDom` (`Fn.instr`). Nothing else is asked of the point: not its successors (the path ends
  there), nor sp, the registers or the arguments, since the theorem says nothing of the state at a
  stop. The instructions before it are checked by their own rules (the frame by `[sp]`). `Fn.check_sound_stop` and `Prog.soundStop` (`RV32/Sound/Main.lean`,
  `Prog.lean`) give `MeetsStop ... f.stops`; `Fn.check_sound` and `Prog.sound` still give `Meets` and
  ask for `f.stops = []` (by `rfl`), so a module without stops is the text it was before.
- (Unit U20c) A callee may have stops. `Prog.okAS` (`RV32/Check.lean`; `Prog.ok` is it with nothing
  assumed, `Prog.okA` with assumed callees that have no stops) asks that every function's stops be
  apart from its full region and that every callee's stops (a later function's `Fn.stops`, or an
  assumed entry's list) be among its caller's. `call_sound` and `tail_sound` (`RV32/Sound/Call.lean`,
  `Tail.lean`) compose a callee's `MeetsStop` by `VerifiedImgStop.call_widen` (`RV32/Stop.lean`, the
  `VerifiedImg.call_widen` of a callee with stops): a callee that returns goes on as before, and one
  that reaches a stop leaves the caller's region at one of the caller's stops. `Prog.soundASStop` and
  `Prog.soundAS` (`RV32/Sound/Prog.lean`) take an assumed callee's contract as `MeetsStop` with its own
  list. The Rust record builder adds the stops of every callee of the table to the record's (called
  at a live point or not), so a caller's list is its own live stops and its callees', through every
  level; Rust refuses a record whose list misses a callee's stop (`[call]`) or holds a stop inside its
  full region (`[set]`).
- (Unit U20c, question 8 (a)) An assumed callee may stop. The `--assume` screen ends a path at `jal ra`
  or `jal x0` to a stop, and at `jalr ra` or `jalr x0` through the register the `auipc` just before it
  sets (which nothing else jumps to); a `ret` must still be reachable from the entry, and from every
  reachable instruction a `ret` or a stop. The stops it reaches from the entry are the assumed
  callee's list. When some assumed callee has a list, the module defines `def assumed` with a fourth
  item per entry (its stops, pinned by the audit), decides `Prog.okAS`, and the hypothesis is
  `hA : ∀ p ∈ assumed, MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2`: an entry without stops states
  `MeetsStop ... []`, which is `Meets` (`MeetsStop.nil_iff`). When no assumed callee has a list the
  module is the text it was before. Like the rest of the screen this is a heuristic, not a proof: the
  list is what the screen sees, and a callee that reaches a stop through a path it does not see makes
  the hypothesis false and the result vacuous.
- The Rust record builder lists the stops called at live points (as the Lean checker accepts them) in
  increasing order of address. A point reached only from the stop call (the instruction after it) is
  dead, as after a dead edge (unit U11).
- A function with stops and no live return (every path stops) is refused by Rust unless its signature
  says `ensures false`; the theorem then says it never returns. The Lean checker accepts such a record
  (the rule is in Rust only); the module of a refused one states only `fn.check code = true`.
- The module defines the list as `def stops` (`def stops_i` in a set) when it is not empty; `meets`
  and `proved` (`meets_i`, `proved_i`) state `MeetsStop ... stops`. The audit (`lean::audit`,
  `lean::audit_set`) pins each `def stops` to the record's list, byte for byte, and refuses any other.
- `safe prove` reports a function with stops as `proved_may_stop (stops NAME@ADDR, ...; ...)`, exit
  code 0; its row's `result` and its ledger `status` are `proved_may_stop`, and both list `stops`
  (name, address). `proved` keeps meaning that every run returns. With assumed callees the word stays
  `proved_assuming` and the stops are listed in the same way; an assumed callee with stops shows them
  after its signature (`(stops NAME@ADDR, ...)`), and its entry of the row's `assumes` and the
  ledger's `callees_assumed` has `stops`.

The assumption (question 5 (a)), not part of a theorem:

- ABORT-1: after the hart fetches an instruction from an address of `stops`, no instruction of the
  verified function's region runs until the chip resets or halts, unless a debugger changes the pc.
  Grounds, for the fixture's build: `abort` and `__assert_func` build a message in their own frame and
  call `esp_system_abort`, which calls `panic_abort`; `panic_abort` writes `g_panic_abort` and
  `g_panic_abort_details`, runs `unimp` (an illegal-instruction exception), then `j .` (disassembly).
  The exception goes from `_panic_handler` to `esp_panic_handler`, which prints, sets the reset reason
  and calls `panic_restart`, then `esp_restart_noos` and the ROM's `software_reset_cpu` (ESP-IDF v6.1.1
  source, `panic.c` and `system_internal.c`, under the default `ESP_SYSTEM_PANIC_PRINT_REBOOT`; the
  core dump and gdbstub are not linked in the fixture, by its symbol table). With a debugger attached,
  `esp_panic_handler` puts a breakpoint at the `unimp` and returns to it; the next instruction is still
  `j .`. A second exception inside the panic (a task stack with no room for the stop path, which uses
  0x70 bytes in `abort` alone, then the exception frame) also ends in `panic_restart` (source). Between
  the stop's entry and the `unimp`, interrupts may run and FreeRTOS may switch tasks; the stopped task
  never goes on. Not checked: a build with gdbstub, a build changed so that the panic returns, every
  function `esp_panic_handler` calls, and the panic path's disassembly past `panic_abort`.

Not covered: what the stop path writes. It writes memory the function holds no capability for: the
stack below the current sp, the globals of `panic.c` (`g_panic_abort`, `g_panic_abort_details`), UART
and watchdog registers, and the reset reason in LP_AON (`esp_reset_reason_set_hint`). The theorem ends
at the stop's entry and says nothing of these writes. The chip then resets; of what survives a reset
(the reset reason, RTC memory, flash) the fixture's stop path writes only the reset reason, as read in
`panic.c` without following every callee.

Not stops: `esp_restart` (it runs the registered shutdown handlers, any code, before the reset, so the
grounds of ABORT-1 fail), the ROM's `abort` and `__assert_func` (they call through a table of system
calls that ESP-IDF fills, an assumption about the ROM not made here), and the ROM's `software_reset*`,
still refused by name ("The ROM" above).

### Results that may not terminate (units U23a and U23b, decided 2026-12-09)

A function that waits for a peripheral register, a global variable or a CSR to change (a polling loop)
has runs in the model that never end, since the value it reads is arbitrary after every step. `Meets`
and `MeetsStop` say that every run terminates, so no such function meets them. Unit U23a adds, beside
the current definitions (docs/rv32/u23-may-loop-design.md, option (m1)):

```lean
-- RV32/Spec.lean
abbrev ExecP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.ExecP (Step c P) (InD D) Q

def VerifiedImgP (c : Code) (D : Dom) (entry : Word) (sp : Spec α) (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → ExecP c (sp.perm a s) D (sp.DoneOrStop stops a s) s

-- RV32/Sem.lean
def MeetsP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) (stops : List Word) : Prop :=
  VerifiedImgP c D entry (Sig.spec σ T) stops
```

`Core.ExecP` (`Core/Reach.lean`, the definition AArch64's partial results use; RV64's `ExecP` is proved
equivalent to it, `ExecP.iff_core`) says that, for every `n`, the first `n` steps of every run stay in the function, are never stuck there, are steps the
permission allows, and stop only outside the function, where the postcondition holds (`Core.ReachP` is
indexed by the number of steps). So `MeetsP` says of every finite prefix of every run what `MeetsStop`
says of a run while it is in the function: it touches only what the permission allows, never gets
stuck, and keeps the sp rules. A run that leaves the function has returned to the entry `ra` with the
kept registers and the postcondition, or is at the entry of one of `stops`. `Exec`, `VerifiedImg`,
`VerifiedImgStop`, `Meets`, `MeetsStop` and every current result are unchanged.

What `MeetsP` does not say:

- That a run terminates. A run may stay in the function for ever.
- Where a run that does not terminate goes round. It does not say that only the loops the record marks
  (an `inv` without `decreases`, from unit U23b) can do so: any loop may (the design's (m2) is not
  adopted).
- Anything about a function that never leaves its code from any entry state: such a function meets
  `MeetsP` whatever its postcondition and its stops, and `pre_sat` does not exclude this. The check
  against it (from every live point a path to a return, a tail call or a stop, unless the signature
  says `ensures false`; the design's question 5 (v1)) is in the Rust front end since unit U23b,
  outside the theorem (below).

Proved, not trusted (`RV32/Partial.lean`): a result that terminates gives one that need not
(`VerifiedImgStop.toP`, `VerifiedImg.toP` for any stops, `MeetsStop.toP`, `Meets.toP`); more stops
weaken it (`VerifiedImgP.mono`, `MeetsP.mono`); the memory frame for every prefix
(`VerifiedImgP.frame`); the call rules for every prefix of the caller's run, with a callee that need not
terminate (`VerifiedImgP.call_widen`, `VerifiedImgP.call_widenAt`, from `ReachP.bindNest`,
`ReachP.bindNestAt` and `ReachP.widen`; a callee that terminates gives its `VerifiedImgP` by `toP`); and
the machine-level theorems `VerifiedImgP.hw`, `hwio` and `hwenv`. These have two of the three conjuncts
of `VerifiedImgStop.hw`, `hwio` and `hwenv`: every finite machine execution (`HwRun`, `HwIoRun`,
`HwEnvRun`) that is still in the function can step, and every step it can take is one the permission
allows; one that has left the function is in `Spec.DoneOrStop`. There is no termination conjunct, and
each conjunct is about a finite execution, with nothing said of what follows its last state.

Unit U23a stated no result with `MeetsP`. Since unit U23b (docs/rv32/u23-may-loop-design.md, "U23b
の完了") a function whose signature is `partial` (`#: partial fn`, the shared `Typed.Sig.isPartial`)
may have loop heads without `decreases`: the Lean checker's `edgeOk0` asks no measure of a backward edge
in such a function, and `Fn.check_soundP` (`RV32/Sound/Main.lean`) proves that an accepted function
meets `MeetsP c f.dom f.entry T f.sig f.stops`, for every accepted function, `partial` or not (the
invariant rule `Core.ReachP.cycle`, with the first step of a point taken from the same step lemma as
the total proof). For a set, `Prog.soundP` and `Prog.soundAP` (`RV32/Sound/Prog.lean`) give it with
the callees of the set and assumed callees; in unit U23b a callee was still total, so its `MeetsStop`
was what the caller used. Since unit U23c (docs/rv32/u23-may-loop-design.md, "U23c の完了") a callee
may be `partial` when its caller is: `Prog.okAS` refuses a `partial` callee of a total function and
accepts it in a `partial` one, and the caller's proof uses the callee's `MeetsP`. The step lemmas of a
call and a tail call (`call_sound`, `tail_sound`) are stated once for a predicate of runs with the
properties `Runs` asks (`RV32/Partial.lean`: `Reach` and "every prefix" both have them), and a
callee's result gives `CalleeRuns` for either (`VerifiedImgStop.callRuns`, `VerifiedImgP.callRuns`),
so a total caller still uses `MeetsStop` and a `partial` one uses `MeetsP` of a `partial` callee. With
a `partial` assumed callee the hypothesis is, for each assumed callee, `MeetsP` when its signature is
`partial` and `MeetsStop` when it is not (`Prog.soundAL`, `soundALP`, `soundALStop`); the module
spells the hypothesis out (`hA`, with `if p.2.1.isPartial then ... else ...`), and the audit pins it.
A set with no `partial` assumed callee gets the module it got before. The total theorems (`Fn.check_sound`, `check_sound_stop`, `Prog.sound*`) take `f.sig.isPartial = false`
as a default argument `by rfl`, so a total function's module and statement are unchanged. Such a
function's result is `proved_may_loop` (docs/typed/cli.md); its module states `MeetsP ... stops` with
`stops` the record's (possibly `[]`), and the audit pins `isPartial := true` and `MeetsP`.

The check against a vacuous result is in the Rust checker, not the theorem: in a `partial` function
whose signature does not say `ensures false`, from every point of the record that is neither
unreachable nor dead a return, a tail call or a stop must be reachable along the live edges (a call
goes on to its next instruction), or the function is refused (`[ret]`). It is not part of `Fn.check`,
so a record the Lean checker accepts may fail it; the theorem does not depend on it. It does not
exclude a function that, from some entry states the precondition allows, never leaves: the path it
finds may be one the values at run time never take (a polling loop whose register never changes).

The assumptions, for a result that need not terminate (not part of a theorem):

- The environment assumptions below that hold while the function runs (the interrupt assumption, the
  exclusivity of read-write borrows, FIELD-1, LEND-1, IO-1, IO-2) hold for as long as the run goes on,
  without bound when it never returns. Their wording is unchanged.
- IO-3 and IO-4 are stated for `Meets`, which says that the function returns: a write that resets the
  chip or stops the CPU, or a cross-core interrupt whose handler does not return, gives a run on the
  chip that does not return. `MeetsP` does not say that the function returns, and `VerifiedImgP.hw`,
  `hwio` and `hwenv` speak only of finite machine executions. A run on the chip cut short at some
  point (a reset, a stopped CPU, a handler that never returns, a watchdog) has, up to that point,
  taken steps of the machine; under IO-1, IO-2 and the interrupt assumption that prefix is an
  `HwIoRun` (an `HwEnvRun` with the function's globals), which the theorems cover. So a `MeetsP`
  result needs neither IO-4 nor the part of IO-3 about writes that reset the chip or stop the CPU.
  This is a reading of the model against the chip, as IO-3 itself is, not a theorem about resets or
  interrupts: `HwStep` has neither.
- IO-3 is still needed for a write that puts the core to sleep and lets it resume: the run is not cut
  short there, and what the theorems say of the steps after the wake holds only if the sleep leaves
  the registers and the memory the function holds as a machine step would.

Environment assumptions for the ESP32-C61 under ESP-IDF (decided 2026-12-03). None of them
is part of a theorem:

- Interrupt handlers write only below the current `sp` of the interrupted code (ESP-IDF saves
  registers there, `components/riscv/vectors.S`), to memory the verified function holds no
  permission for and (unit U15a) to its globals, the constant ranges, which the theorem lets change
  after every step, and they restore every register. Only the save macro was read.
- No other FreeRTOS task, no interrupt handler and no DMA transfer writes or, for buffers the
  function writes, reads the function's buffers or live stack while it runs. The buffers are the
  borrowed ranges over parameters; the constant ranges (globals, unit U15a) are not covered by this
  assumption, since the theorem lets anything write them.
- FIELD-1 (unit U18b, question 6 (a) of docs/rv32/u18-loaded-ptr-design.md, decided 2026-12-06): no
  other FreeRTOS task, no interrupt handler and no DMA transfer writes a borrowed range that has word
  fields while the function runs. It is the assumption above, named for the ranges with fields
  because the safety of a `proved` function with fields depends on it: such a function loads a field
  and uses the word as an address, so if another agent changed the field, the function could read or
  write outside what its signature names. A changed field used as a jump target could also
  transfer control to unchecked code, even when the contract names a known stop. (For a range without fields, a write by another agent
  changes values the function reads but not where it writes.) The refusal of a borrow whose base the
  entry constraint fixes to one address (`infer::fixed_borrows`, unit U15a), which keeps a global
  written by interrupts from being named as a borrow with fields, is a check of the Rust front end
  and is outside the theorem; a base narrowed to two addresses passes it. Since unit U22b a callee's
  range with fields is a range its caller lends (read-only), so the callee's FIELD-1 is the caller's
  FIELD-1 for the same bytes over the call, or (unit U22c) LEND-1 when the range is the caller's stack.
- LEND-1 (unit U22c, question 4 (a) of docs/rv32/u22-callee-cap-design.md, decided 2026-12-08): no
  other FreeRTOS task, no interrupt handler and no DMA transfer writes a range a function lends a
  callee while the function runs. It is the assumption above (the function's buffers and live stack),
  named for the lent ranges: a range lent from the caller's stack is a buffer of the callee and part of
  the caller's live stack, at or above every sp the callee may set, so an interrupt that saves
  registers below sp does not touch it, and the callee's fields there (the slots' types) rest on it as
  FIELD-1 does for a borrowed range. What the assumption does not cover is a callee that keeps the
  address after it returns (in a global variable, a device register or a structure another agent
  reads), so that another agent writes the bytes later, when they may be another frame: the theorem
  stays true (it is about the run until the function returns), but the assumption for the later run
  becomes implausible. The Rust side screens stores outside the
  callee's own stack for words whose types mention variables of borrowed bases. It refuses stack
  loans to assumed callees and when a nested callee has such a store. For direct stores U133 allows
  an exception only if every live nonconstant external store can be traced to a fixed offset in
  a nonempty caller argument borrow. A one-past cursor is allowed only when the loan starts strictly
  above the bottom of the frame. An immediate word reload can use an entry field for this screen
  along a unique fall-through path across branches and demonstrably disjoint stores. This does not
  restore any field type in Lean. See `Fn::keeps_borrow` and `Fn::retained_reload` in
  `crates/nocompiler-typed/src/rv32/check.rs`. The screen is a heuristic outside the theorem.
  It may miss retention when no stored type mentions a borrowed base, for example after masking
  a pointer. It does not establish the provenance of arbitrary copied payload bytes.
- Nothing writable holds the code, and the code is not changed while it runs.
- What a peripheral access may do: IO-1 to IO-4 ("The peripheral window" above; IO-4, the cross-core interrupt's handler returns, since unit U21a). That no capability and no stack byte is a peripheral register is no longer an assumption: it is a conjunct of `Sig.Pre` (unit U14a). Every address of a capability is RAM the hart may access: the model's memory is total, so an access fault (unmapped address, a protection fault) is not excluded by the theorems. Not checked against the TRM. A result that need not terminate (unit U23a) needs neither IO-4 nor the part of IO-3 about writes that reset the chip or stop the CPU ("Results that may not terminate" above).
- For a result that need not terminate (unit U23a), each assumption here that holds while the function runs holds for as long as the run goes on, without bound when it never returns ("Results that may not terminate" above).
- A stop never comes back: ABORT-1 ("Stops" above, unit U20a). The `proved_may_stop` results
  (unit U20b) rest on it.
- ECALL, EBREAK, MRET, WFI, atomics and fences are not in the model. The CSR instructions are
  (unit U19a), with CSR-1 to CSR-3 ("CSR instructions" above).

## Not trusted

- Compilers and assemblers: results are about the instructions in the image.
- Annotations and whoever wrote them: the checker re-checks them, so a wrong one causes rejection.
- The Presburger certificate search (`Typed/Search.lean`): its output is checked by
  `Cert.check`, which is proved sound.
- The program logic and adequacy theorems: proved from the definitions.
- The binary analysis toolkit: nothing it computes is an input to a guarantee.
- For RV32, the Rust checker (`crates/nocompiler-typed/src/rv32/check.rs`) and its inference of types: `safe prove` runs Lean on what they produce and the kernel decides it again; a Rust error can make a proof fail, not succeed. (`lean::audit` and the axiom report are second checks on the text and the theorem; the kernel is the check. The witness for `pre_sat` is found in Rust and checked by the kernel in the same way.)

## RV64 partial correctness

`Typed.Fn.check_soundP` proves `Typed.MeetsP`. The correspondence in `Typed/SemPartial.lean`
identifies RV64's `ReachP` and `ExecP` with the generic Core judgments using a PC in the
function domain and `exit = none` as the live-state test. `Final` includes an exit while
the PC is still in the domain. RV64 keeps its own `Spec.Done` return and process-exit cases
and derives its bytewise memory frame through `VerifiedImgP.frame`. AArch64's
`MeetsFP` includes the frame in its postcondition and takes `Mapped` and `Protected`
as premises.

`VerifiedImgP.hw` specializes the partial adequacy lemmas to the signature. Given entry,
its precondition, a loaded and protected code image, and a 4-byte-aligned code base, every
live state reached by a finite `HwRun` can take a modeled hardware step, and every
`HwStep` from there respects the permission. If the run reaches a final state, the
signature's `Done` holds. A run can continue indefinitely. This is a theorem about the
repository's memory-fetching RV64 model. The loader, actual memory mappings, platform
behavior and fidelity to physical hardware remain outside the theorem.

## Known gaps

- Checker-only results trust the Rust implementation.
- The link between the ELF file and the process image is an assumption (`Code.Loaded`).
- The RISC-V semantics are tested against Sail, not proved equal to it.
- RV64 partial proofs are exported for leaf functions. The Lean theorem `Fn.check_soundP` also supports calls when their required `MeetsP` hypotheses hold.
- AArch64: no exceptions, interrupts or MMIO. The checker does not check natural alignment of
  `ldr`/`str` (see [environment.md](environment.md)).
- There is no automated axiom audit over every declaration. `safe prove` for RV32 audits the one theorem it reports, `proved`, transitively (`Lean.collectAxioms`); it uses `meets` and `pre_sat`.
- RV32: the profile is a function with loads from borrowed byte ranges and stores into borrowed read-write byte ranges (docs/rv32/phase4-design.md, docs/rv32/phase5-widening-design.md, unit U7), the ranges over parameters with word fields preserved until explicitly discarded (U122), a `lw` at a field getting its value (units U18a and U18b, "Word fields"; an ordinary or tail call may forget fields, units U127 and U131), and a stack frame: sp moved by `addi sp, sp, d` to the entry sp plus an offset in `[-stack, 0]`, 4-byte slots saved at an offset from the entry sp and read back, accesses in the stack region at or above the current sp (unit U8); calls inside a closed set (unit U9b: `jal ra`, `c.jal`, `auipc` + `jalr ra`; every callee proved in the same run; see "A closed set of functions"; a callee may borrow the caller's globals, unit U15b, and ranges the call lends from the caller's argument borrows, unit U22a, or from its stack at a call, unit U22c), and tail calls to a callee of the set (unit U12: `jal x0`, `c.j`, `auipc` + `jalr x0`, the frame torn down); byte fields, fields on a constant range or promised exit fields on a callee's read-write range, heap borrows, tokens, calls through a register of unknown value, calls to the ROM other than to a function of the set read from the ROM image (`--rom`, unit U17a, "The ROM"), calls to a function outside the set, and recursion through the callee table are rejected. The model has `lw` and `sw` steps for the peripheral window since unit U14a, and the checker accepts a `lw` of a word of the window (U14b) and a `sw` of a word outside the blocks of `ioDeny` (U14c); any other access to the window is rejected. The Lean `Meets` has no memory frame; `VerifiedImg.frame` proves it separately and no `proved` result states it yet (see the table above).
- RV32: that a `proved` function is the code the board runs is the assumption `Code.Loaded` and the environment assumptions above; neither is checked against the ESP32-C61 TRM or by running on the board.
