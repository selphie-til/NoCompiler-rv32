# Verification commands

`nocompiler safe --help` and `nocompiler equiv --help` list the commands. The standalone `nocompiler-typed check|link` and `nocompiler-rel` take the same arguments as the unified commands.

## Inputs

`safe check` reads typed assembly. It selects the target from `--target`, a recognizable linked image, or assembly detection, with RV64 as the fallback. `--prove` requires both `--image FILE.elf` and `--export-lean OUT.lean`. `safe link` checks groups of RV64 files.

`riscv32` (`--target riscv32` or `rv32`; `riscv` still means `riscv64`) names the ESP32-C61 RV32IMC target. A `#! target riscv32` line in a typed assembly file selects it, and so does an ELF32 RISC-V file (class and `e_machine` in the header). The checker and its Lean proof for it are Phase 4 and do not exist: `safe check`, `safe link`, `safe prove`, `safe skeleton`, `safe verify-text`, `equiv check|infer|prove|sig` and `verify` stop at once with `riscv32: the type checker and its Lean proof are not implemented yet (Phase 4)` and exit 3, and never run the RV64 checker. What works now is reading: `nocompiler safe disasm FILE.elf --function SYM [--target riscv32] [--lean]` prints one function of an ELF32 firmware image or object (its address, length, encoding and instruction; `--lean` adds the `NoCompiler.RV32.Code` term) and checks nothing.

`equiv check` and `equiv infer` accept RV64 linked `FILE:ENTRY:SIZE` ranges, with decimal or `0x` numbers. `equiv prove` takes two `FILE.s[:FUNCTION]` inputs and accepts `--target` for ambiguous assembly.

## Exit codes

| Command | 0 | 1 | 3 | Other |
| --- | --- | --- | --- | --- |
| `safe check` | accepted, or the requested proof succeeded | rejected, or the requested proof was not established | invalid input, artifact I/O error, riscv32 | |
| `safe prove` | the selected proofs succeeded | a proof was not established | unreadable source, unknown function, result-file error | |
| `safe verify-text` | `matches` | `differs` | invalid input | |
| `safe disasm` | the function is listed | an instruction outside RV32IMC (the lines before it are printed) | not an RV32 ELF32 file, no such function | |
| `equiv check` | `checker-accepted` | `unknown` | linked-range load error | |
| `equiv infer` | candidates found | no candidates | linked-range load error | |
| `equiv prove` | `proved`, `checker-accepted` (without `--prove`), `sides` | `unknown`, `proof-mode-mismatch` | unreadable or mismatched sources, bad output registers, unsupported AArch64 options, riscv32 | **5** `resource-limit`, **6** `tool-error` |

Usage errors exit **2**; `--help` exits **0**.

## Output

For `safe check --prove`, `functions[].evidence.kind` is `total` or `partial` when
Lean evidence is present. The RV64 partial leaf path emits `meets_<function>` with
`Typed.MeetsP` and supports `--certs`. AArch64 uses the same theorem naming with
`A64.MeetsFP` for partial leaves and `A64.MeetsFA` for functions with calls. Partial
evidence guarantees safe execution for every finite prefix and the specified
postcondition at a final state. The status `proved` records successful proof checking.
Only total evidence guarantees termination. RV64 partial leaves share a single audit
on the normal path. If the batch fails, each leaf can be checked in a standalone
module. Evidence for a successful retry points to that module, while any failed
leaf keeps the proof attempt failed. RV64 requests involving accepted partial callers or
a mixture of accepted total and partial functions report a blocked proof attempt.
See [the model and its assumptions](../isa/trust.md#rv64-partial-correctness).


**`safe check`**
- `--ledger FILE` writes JSON: `schema_version`, `target`, `checker_status`, `status`
  (`checker-accepted`, `checker-rejected`, `proved`, `unknown`), and `proof_attempt` when a
  proof was requested.
- One rejected function makes the command exit 1, but other functions can still be accepted or
  proved. Check each function's evidence and assumptions.
- An accepted file may rely on assumed contracts, or contain no safe body at all.

**`safe prove`**
- JSON Lines, one row per function; `result` holds the proof or the failure.
- Memory cap per job: 4 GiB by default (`--mem` or `KERNEL_MEM`).
- `--ledger-from` rebuilds a report from existing JSON Lines without re-checking them against
  the source.

**`safe verify-text --json`**
- `matches` or `differs`, with rules and line numbers. It only ties the text to the object; it
  proves nothing about the contract.

**`equiv check --json` / `equiv infer --json`**
- `check` lists its reasons and the lemmas it used. The straight-line checker may rely on
  user-supplied facts and assumed lemmas.
- `infer` reports a sampled divergence when it sees one. Without `--json` it prints
  certificate text.

**`equiv prove`**
- One versioned JSON object. Read `status` first: `proved` means a Lean theorem;
  `checker-accepted` means checker evidence only.
- `--prove` requires a Lean proof for exit 0. `--kernel` additionally requires kernel mode;
  otherwise the result is `proof-mode-mismatch`. `--no-dag` selects the path checker in that
  case.
- Fields include the proof class (`partial`, `total`, `total-left`) and the mode. Default mode
  may use compiled Lean evaluation; check the theorem and its axioms for the trust basis.
- `--sides` reports the linked images and labels only.
- Memory cap per job: 4 GiB by default (`--mem` or `REL_MEM`).
- Some malformed inputs and proof failures currently appear as `unknown`.

**`verify`**
- Its own versioned JSON. It succeeds only when the kernel proves the replacement theorem; see
  [replacement proofs](relational.md#replacement-proofs-verify).

### What `unknown` means

A rejected certificate, an unsupported path or a failed search leaves the claim unknown. A
random sample with differing results is only a candidate counterexample: the input must satisfy
the precondition and both runs must be reproducible. There is no replay-validated
counterexample format yet. See [trust.md](../isa/trust.md) for the trust base.

## Compiled objects: `safe skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) into the checkers and keep the text tied
to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler safe skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler safe annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler safe verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`safe skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the
function as assembly that clang re-assembles to the same bytes and relocations (target from
`e_machine` by default). An ELF32 object or `--target riscv32` is refused with the Phase 4 message.

- Branch targets become labels: `.L<sym>_<offset>` (RISC-V), `.Lo<offset>` (AArch64).
- Relocations are written with their symbols. RISC-V: `call`/`tail`, `%pcrel_hi`/`%pcrel_lo`
  (with a `.Lpcrel_<offset>` label), branch and `jal` targets. AArch64: `bl`/`b`, `adrp`,
  `:lo12:`. Any other relocation is an error (exit 3).
- Local data the function references is copied after it with the object's flags and bytes. On
  AArch64 each copied `.rodata.X`/`.data.X`/`.bss.X` defines a label `X` with dots replaced by
  `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V) or `// <offset>: <word>`
  (AArch64), in llvm-objdump's spelling.

**`safe annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for
a missing label, or a second block for a label, is an error (exit 3).

**`safe verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is
exactly the object's function. Each difference is printed as `FILE:LINE: [rule] message` (exit
1); a match exits 0.

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus `#` lines; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | same relocations (offset, type, symbol, addend) |
| `text-data` | every data section has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment matches the object |

`safe check FILE.s --object OBJ.o` compares only the checked instructions.
