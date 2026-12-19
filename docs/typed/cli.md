# Verification commands

`nocompiler safe --help` and `nocompiler equiv --help` list the commands. The standalone `nocompiler-typed check|link` and `nocompiler-rel` take the same arguments as the unified commands.

## Inputs

`safe check` reads typed assembly. It selects the target from `--target`, a recognizable linked image, or assembly detection, with RV64 as the fallback. `--prove` requires both `--image FILE.elf` and `--export-lean OUT.lean`. `safe link` checks groups of RV64 files.

`riscv32` (`--target riscv32` or `rv32`; `riscv` still means `riscv64`) names the ESP32-C61 RV32IMC target. A `#! target riscv32` line in a typed assembly file selects it, and so does an ELF32 RISC-V file (class and `e_machine` in the header). Three commands work on it: `safe disasm` reads, `safe check` checks and `safe prove` proves in Lean one function, or a closed set of functions, of an ELF32 image (below). The rest (`safe link`, `safe skeleton`, `safe verify-text`, `equiv check|infer|prove|sig` and `verify`) stop at once with `riscv32: the type checker and its Lean proof are not implemented yet (Phase 4)` and exit 3, and never run the RV64 checker; `safe prove` does the same for a typed assembly text (`#! target riscv32`), and takes an ELF32 image only with `--function` and `--ann`. `safe check` has no riscv32 front end for typed assembly text: a `#! target riscv32` file, `--target riscv32` with a text file, and `--image` with an RV32 image say `riscv32: typed assembly text is not checked; check one function of an ELF32 image: ...` and exit 3.

### `safe batch ELF --infer [--prove]` (riscv32)

Select all firmware entries, or repeat `--function SYM` to select roots. The batch driver
discovers dependencies, proposes missing contracts and runs the usual RV32 checker.
Use `--ann-dir DIR` for supplied contracts, `--rom ROM.elf` for ROM dependencies and
`--prove` to require the same Lean and axiom checks as `safe prove`. The batch driver
never assumes an external callee. Inferred field borrows require explicit review because
they exclude device memory. Such rows are marked `needs_review` and receive no proof.
Review each inferred signature before applying the result.

```sh
nocompiler safe batch esp32c61.elf --infer --function nc_sum --prove \
  --report results.json --html results.html
```

Without `--report`, JSON goes to stdout. Output files must be new. A partial run writes
its report and exits with status 1. `--previous OLD.json` matches unique names across
address changes. If a name occurs more than once in either input, the address must
also match. Duplicate rows for the same name and address are rejected. Adding
`--changed-only` skips unchanged proof requests and marks them `skipped_unchanged`,
which does not count as a proof. The JSON report groups first failures in `blockers`
and lists static call cycles in `static_cycles`. Individual `blocker` records can include
the failing member, rule and byte offset. See [batch verification](../rv32/u37-u47-batch.md)
and [diagnostics and iterative repair](../rv32/u48-u60-batch.md).

For a straight-line sequence ending in a call to a known stop, `--infer` can propose
`ensures false`. The checker must still prove that no path returns normally. A
`proved_may_stop` result covers execution up to the named stop. See the
[firmware cases](../rv32/u61-u65-batch.md).

### `safe check ELF --function SYM --ann FILE.ann` (riscv32)

```sh
nocompiler safe check esp32c61.elf --target riscv32 --function nc_sum --ann nc_sum.ann \
    [--function SYM2 --ann FILE2.ann ...] [--export-lean OUT.lean]
```

checks one function, or the functions of a closed set (below), of an ELF32 firmware image (code in sections such as `.flash.text` and `.iram0.text`) or relocatable object. The instructions are the function symbol's bytes, read from the ELF (the parcels `safe disasm --lean` prints); there is no assembly source. The target is read from the image, so `--target riscv32` may be left out. `--function` and `--ann` are required, and are an error (status 2) for any other target. Each may be repeated; the nth `--function` goes with the nth `--ann`, and a count that differs is status 3. `--ledger`, `--states`, `--object`, `--image`, `--export-json`, `--prove`, `--certs` and `--lean-dir` are refused for riscv32 (status 3).

The `.ann` file is the format of `safe annotate` (above), for one function. Its header is the signature; `[at LABEL]` blocks carry an `inv` (a loop head) or a `join` (a point several forward edges reach) at an instruction, named by its byte offset from the function's start: `.L<sym>_<hex offset>` (the label `safe skeleton` gives RISC-V instructions), or `<sym>` for offset 0. `nc_sum.ann`, `nc_qmul.ann` and `nc_pixel_index.ann` are in `tests/rv32/fixtures/`, next to `esp32c61.elf`:

```text
#: fn nc_sum [p, n]
#:   in     a0: int(p), a1: int(n)
#:   borrow p ↦ bytes[4n] ro
#:   where  4 ∣ p
#:   out    a0: int
#:   stack  0

[at .Lnc_sum_4]
#: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i
```

- A point reached by one edge needs no annotation: it has the type that edge gives. A point reached by several, or by none from before it, needs a `join`; a loop head needs `inv [vars] regs where facts decreases EXPR`. In a function whose signature is `partial` (`#: partial fn NAME [params]`, unit U23b) a loop head may omit `decreases`; without `partial` the record is refused ("a loop head needs `decreases EXPR` ... or the function must be `partial`"). At an annotated point a listed register has the type written (`a4: int` is any word), a register that every forward edge agrees on and the loop does not write keeps its type, and any other is any word. The kept registers (`ra`, `sp`, `gp`, `tp`, `s0` to `s11`) and `x0` cannot be annotated; they must hold their entry values at the return, and gp is never written (`[gp]`, unit U15c).
- `int(e)` means the 32-bit word is `e` modulo 2^32. There is no `u32`/`i32` yet, and `u64(..)`/`i64(..)` are refused; say `where 0 ≤ x < 2^32`. `with` hints are not read (the instantiation of the next point's variables is searched).
- The profile is what `lean/NoCompiler/RV32/Check.lean` has: every register-writing instruction of RV32IM (the arithmetic rule table, below), loads (`lb` `lbu` `lh` `lhu` `lw`) from a borrowed byte range (`borrow b ↦ bytes[n] ro` or `rw`, over the parameters), stores (`sb` `sh` `sw`) into a borrowed read-write byte range (`borrow b ↦ bytes[n] rw`), `beq` `bne` `blt` `bge` `bltu` `bgeu`, `auipc`, `jal x0` and `jalr x0, 0(ra)`, calls and tail calls inside a closed set (below), a stack frame (below), and a CSR instruction that reads only a CSR of `csrRead` (`cycle`, `mhartid`, `mstatus`, `mtvec`, `mintthresh`, `mintstatus`; unit U19b) and writes only `mintthresh` (unit U19c), whose destination is a fresh unknown word (`csrr a5, mstatus` in `panic_prepare_frame_from_ctx.ann`, `rdcycle s0` in `esp_log_early_timestamp.ann`, `csrrw a5, 0x347, a5` in `vPortEnterCritical.ann`; any other CSR instruction is `[profile]`, and the message says which table it misses: `it writes CSR 0x305, which is not in csrWrite (mintthresh; ...)`); word fields on a borrow (next item), and no byte (`u8`) field, `heap` or guard. A load or store must lie inside one borrowed range (a store: a read-write one) and be aligned to its width, which the entry `where` must give; a store into a read-only range is `[store]`, a load out of range `[load]`. Two borrowed ranges, one of them read-write, are apart (`Separated`) in the precondition. `vListInitialiseItem.ann` and `vListInitialise.ann` in `tests/rv32/fixtures/` are store-only. Anything else is rejected with `[profile]`.
- A word field (units U18a and U18b, [u18-loaded-ptr-design.md](../rv32/u18-loaded-ptr-design.md)): `borrow p ↦ bytes[4] ro {0: int(0x600B0000)}` says that the 4-byte little-endian word at `p + 0` is `0x600B0000` (modulo 2^32); for riscv32 a word field is 4 bytes, so `{0: int(a), 4: int(b)}` is allowed and `{0: int(a), 2: int(b)}` is an annotation error (`fields 0 and 2 overlap`, status 3). A `lw` whose address the facts put at a field's address gets the field's expression, which may be a number or a parameter, so a pointer read from a context can address the peripheral window or another borrowed range (`pmu_hal_hp_set_sleep_active_backup_enable.ann`: `a5 := *(a0)`, then words of the PMU). By default the function preserves entry fields. A store that may touch a field's 4 bytes is `[store]` (`... is not known to miss the word field at p + 16`). With explicit `-> {}` on every borrow with fields, a store in an exclusive `rw` range may overwrite a field (U122). From that point the checker discards all entry field values. A full-word write at the exact declared field address can supply a replacement value over entry parameters (U124). With this record a normal or tail call can lend the updated word read-only (U125). The record is cleared on return. See `uxListRemove.task.ann` and `vListInsert.task.ann`. Nonempty exit fields (`->`) other than the entry ones and a field on a constant range (a `global` line, or numbers) are `[sig]`, a field whose bytes may meet a constant range of the signature is `[sig]` (`the word field at p + 0 is not known to miss the global variable ...`), and (unit U22b) a call or tail call that lends a read-write range meeting a field's 4 bytes is `[call]` (below; until U22b a function with fields made no call at all). The signature's facts include `off + 4 ≤ len` and `4 ∣ base + off`; when the entry `where` contradicts them (a field at offset 2 of a 4-aligned range), `safe check` still says `checked` (every point is dead) and `safe prove` refuses it for want of a witness (`[sig] the precondition has no satisfying assignment found`). The witness of `pre_sat` writes each field's word into memory and keeps a range with fields off the code and (unit U18c) off every other range with fields, so a field may hold another borrow's base: `borrow c ↦ bytes[36] ro {0: int(h)}` with `borrow h ↦ bytes[8] ro {0: int(0x600A9C00), 4: int(0x600AF000)}` is two levels (`modem_clock_coex_configure.ann`). `proved` with fields rests on the environment assumption FIELD-1 of [trust.md](../isa/trust.md#trusted-rv32) (no other task, interrupt handler or DMA writes the range while the function runs). The `.ann` files `pmu_hal_hp_set_*`, `spi_flash_hal_check_status`, `spi_flash_hal_gpspi_check_status` and the 16 `modem_clock_*` files of unit U18c (`modem_clock_hal_*` one level, `modem_clock_*_configure` two) in `tests/rv32/fixtures/` use fields.
- A global variable (unit U15a, [u15-globals-design.md](../rv32/u15-globals-design.md)): a header line `global SYM ro` or `global SYM rw` names a data object of the image, and is read as `borrow ADDR ↦ bytes[SIZE] ro|rw` with the address and size of the one `STT_OBJECT` symbol `SYM` of the ELF (`xTaskGetTickCount.ann`: `global xTickCount ro`, the 4 bytes at `0x40809024`). A borrow whose base and length are numbers is a constant range, and the theorem lets other agents (a task, an interrupt handler, DMA) write its bytes at any moment: every read of it is a value nothing in the function controls, two reads may differ, and a value stored there may be gone (docs/isa/trust.md, "Global variables"). Loads and stores are checked as for any borrowed range. Refused as an annotation (status 3): a `global` outside the header, a line without `ro` or `rw`, the same symbol twice, a symbol that is missing, not an object, of size 0 or not inside an allocated section, `rw` on an object whose section is not writable (`.flash.rodata`: `` `global s_mspi_io_num_default rw`: s_mspi_io_num_default is in .flash.rodata, which is not writable ``), and an ELF that is not `ET_EXEC`. Also refused: a borrow whose base the entry constraint fixes to one address (`borrow t ↦ bytes[6] ro` with `where t = 1107369612`, until U15a the way `esp_mspi_get_io.ann` named its table) and a numeric base with a length that is not a number. Write `global SYM ro|rw`, or the numbers (`borrow 1082167332 ↦ bytes[4] ro`). `vTaskSuspendAll.ann` (`rw`), `vPortYieldFromISR.ann` (two `rw`), `esp_mspi_get_io.ann` (a table in flash) and `charge_pump_init.ann` (a 1-byte global, with the callee `efuse_hal_blk_version.ann` in a closed set) in `tests/rv32/fixtures/` use the line. A callee may borrow globals (unit U15b) when the caller names each of them in a `global` line (or a constant-range borrow) that holds the callee's whole range, `rw` for a callee's `rw` (`rw` covers `ro`): `spi_flash_op_lock.ann` names `uxSchedulerSuspended rw` for its tail call to `vTaskSuspendAll`, and `spi_flash_cache_enabled.ann` names `ctx ro` for the tail calls through `cache_hal_is_cache_enabled` to `s_get_cache_state`. Otherwise the call is `[call]` ("the callee `vTaskSuspendAll` touches a global variable this function does not lend: it borrows bytes [0x40809000, 0x40809004) rw and this function borrows no global variable that holds it; ...", or "... borrows it read-only only ...", or "... covers it only in part ..."), also with the callee assumed. A global addressed from `gp` (unit U15c): the header says what gp holds, `in gp: int(__global_pointer$)`, and Rust replaces `__global_pointer$` with the address of that symbol in the ELF (one defined symbol of the name; elsewhere than the header, or without an ELF, it is refused as an annotation, status 3). No instruction may write gp, even one that puts it back before the return: a register write, a load or an `auipc` into gp is `[gp]` (`` `addi gp, gp, 4` writes gp; gp is never written (interrupt handlers address global variables from it) ``), since ESP-IDF's interrupt entry does not set gp and its handlers address globals from it. So gp holds its entry value at every instruction, and a gp-relative address is then a number checked against the `global` lines like any other (`modem_clock_device_context.ann`, `instance.ann`, `esp_register_shutdown_handler.ann`, `esp_flash_app_enable_os_functions.ann`). A callee's `in gp` is checked at a call like its other `in` registers, so the caller needs the same clause (`MODEM_CLOCK_instance.ann`); without it, or with another value, the call is `[call]` ("gp is gp0 at the call, the callee `modem_clock_device_context` needs 1082161924 (mod 2^32); gp keeps its entry value here, and only this function's own `in gp: int(..)` says what it is ...").
- A load from the peripheral window (unit U14b, [u14-periph-design.md](../rv32/u14-periph-design.md)): a `lw` whose address the facts put at a 4-aligned word with all four bytes in `0x60000000..0x600CFFFF` is accepted without a borrow, every block of the window included (`ioDeny` limits stores only). The address is usually a constant (`lui a5, 0x600b5; addi a5, a5, -2048; lw a0, 76(a5)`), but a parameter works too, under an entry constraint such as `where 1610612736 ≤ p ∧ p + 4 ≤ 1611464704 ∧ 4 ∣ p`. The register gets a fresh unknown word every time: two reads of one register are unrelated (the theorem lets every byte of the window change after every step, docs/isa/trust.md, "The peripheral window"), the value is never a pointer (a load through it is `[load]`), and a bound on it needs a mask (`andi a0, a0, 15` gives `where 0 ≤ r ∧ r < 16`). A load that may run past the end of the window, below its start, misaligned, or of 1 or 2 bytes is `[load]`; when the address is known to be at or above `0x60000000`, the message ends with `; and it is not a word of the peripheral window: ...` and names the condition that fails. A store to the window is the next item. `esp_hw_stack_guard_get_pc.ann`, `efuse_hal_get_minor_chip_version.ann`, and `get_act_lp_dbias.ann` with `efuse_hal_blk_version.ann` (a closed set whose callee reads one register twice) in `tests/rv32/fixtures/` need this rule.
- A store to the peripheral window (unit U14c): a `sw` whose address the facts put at a 4-aligned word with all four bytes in `0x60000000..0x600CFFFF`, apart from every range of `ioDeny` (`lean/NoCompiler/RV32/Step.lean`: MSPI0, MSPI1, INTMTX, PSARM_MEM_MONITOR, AHB_DMA, SPI2, MEM_MONITOR, PAU, TEE, HP_APM, CPU_APM, the modem ranges, I2C_ANA_MST, LP_WDT, LP_TEE, LP_APM, BUS_MONITOR, INTPRI, CACHE; each block runs to the next base of `reg_base.h`; from CPU_APM's base to PMU's every byte is denied except the modem clock registers MODEM_SYSCON + `0x4` and + `0x14` and MODEM_LPCON + `0x4` to + `0xF` and + `0x18`, unit U18c; MSPI0 + `0x344`, + `0x354` and + `0x38C` (XTS_DESTINATION, XTS_DESTROY, XTS_PSEUDO_ROUND_CONF), INTPRI + `0x90` (CPU_INTR_FROM_CPU_0) and CACHE + `0x16C` (L1_CACHE_ACS_FAIL_INT_CLR) are open too, unit U21a; [trust.md](../isa/trust.md#trusted-rv32), "The peripheral window", has the table), is accepted without a borrow. For each block `[b, b + n)` the facts must give `e + 4 ≤ b` or `b + n ≤ e`; a parameter address works under an entry constraint such as `where 1611223040 ≤ p ∧ p + 4 ≤ 1611227136 ∧ 4 ∣ p` (HP_SYSTEM). Nothing is recorded: the registers, the facts and the stack slots stay as they were (the window is apart from the stack region and every borrowed range in the precondition, and the theorem makes its bytes arbitrary after every step, so a value written is not read back). A store that may run past the end of the window, below its start, misaligned, of 1 or 2 bytes (`sb`, `sh`), or into a block of `ioDeny` is `[store]`; when the address is known to be at or above `0x60000000`, the message ends with `; and it is not a word of the peripheral window a store may write: ...` and names the condition that fails, or the first block not shown apart (`the 4-byte store at 1611239620 is not known to be apart from HP_APM [0x60099000, 0x6009a000), a block no store may write`). `spi_flash_encryption_hal_disable.ann` (a read-modify-write of HP_SYSTEM) and `esp_reset_reason_set_hint.ann` (LP_AON, its `assert` dead under `where 0 ≤ p ∧ p < 32768`) in `tests/rv32/fixtures/` need this rule.
- The blocks of the window a function reads and writes are reported (unit U14d): an accepted function whose loads or stores are accepted by the window's rules (not a borrowed range, not the frame), at a point that is not dead, gets `; peripheral reads B, ...` and `; peripheral writes B, ...` inside the parentheses of its `checked` line (`rtc_time_get: checked (185 queries, 1445 µs; peripheral reads LP_TIMER; peripheral writes LP_TIMER)`), and the same before `theorem` in a `proved` line. A constant address names its block; any other address names every block the facts do not keep its four bytes apart from (all of them for a parameter anywhere in the window). The names and extents are the bases of ESP-IDF `reg_base.h` inside the window, each block running to the next base (`check::IO_BLOCKS`, the one table of which `ioDeny` is the denied part), with PSARM_MEM_MONITOR from the TRM and the ranges of unit U18c between CPU_APM and PMU: MODEM_SYSCON, MODEM_LPCON and I2C_ANA_MST (the modem `reg_base.h`), each split around the clock registers a store may write and named by its first register (`modem_clock_coex_configure: checked (...; peripheral reads MODEM_LPCON_CLK_CONF; peripheral writes MODEM_LPCON_CLK_CONF)`), and since unit U21a MSPI0, INTPRI and CACHE split around the words U21a opened, each range named by its first register (CACHE + `0x170` to the end of the window is `CACHE_L1_CACHE_ACS_FAIL_INT_RAW`). It is a report of the Rust checker: no theorem states it, and it decides nothing. A function that touches no window prints as before.
- The global variables a function reads and writes are reported too (unit U15d), before the blocks: an accepted function gets `; global reads G, ...` and `; global writes G, ...` inside the parentheses of its `checked` line (`vTaskSuspendAll: checked (19 queries, 39393 µs; global reads uxSchedulerSuspended; global writes uxSchedulerSuspended)`), and the same before `theorem` in a `proved` line. A load or store at a point that is not dead counts for each constant-range borrow of the signature that the facts put its bytes inside, a store only for a `rw` one. A global is named by its `global` line; a borrow written with numbers is shown as its range (`[0x40809024, 0x40809028)`). A callee's own accesses are reported on the callee's line, not on the caller's. Like the blocks, it is a report of the Rust checker: no theorem states it (the theorem bounds the ranges a function may touch by its signature), it decides nothing and it is not counted in the queries. A function that names no global prints as before.
- The arithmetic rule table (U10, [u10-arith.md](../rv32/u10-arith.md)) gives the written register one of three kinds of type. A *linear form* (exact modulo 2^32, so it can be a pointer plus an index or carry a stated value): `lui` (the constant), `addi`, `add`, `sub`, `slli`, `xori rd, a, -1`, `sll` by a constant register, `mul` by a constant (either operand; the other may be any typed register, and a constant times a constant is a constant). A fresh word `x` with facts: `andi`/`and` with a constant `c` (`c = 2^k - 1`: `0 <= x < 2^k` and `2^k | a - x`; `c = 2^32 - 2^k`: `a - x` with `0 <= x < 2^k` and `2^k | a - x`, the pointer rounded down; any other `c`: `0 <= x <= c`), `srli` and `srl` by a constant (`0 <= x < 2^(32-n)`), `remu` by a constant (`2^k`: `a mod 2^k`; other `c > 0`: `0 <= x <= c - 1`), `slt`, `sltu`, `slti`, `sltiu` (`0 <= x <= 1`). An unknown word (`0 <= x < 2^32`) for everything else: `or`, `xor`, `ori`, `srai`, `sra`, `div`, `divu`, `rem`, `mulh`, `mulhsu`, `mulhu`, `xori` other than -1, and the operations above whose operand that a rule needs to be a constant is not one. A signature can state these facts: `out a0: int(r) where 0 <= r <= 1` for an `sltu`; `where 0 <= r < 16384` for `mul` by a constant and `srli 18`. The `.ann` files `esp_ptr_byte_accessible`, `__log10Pow2`, `s_compare_reserved_regions`, `systimer_us_to_ticks` and `spi_flash_chip_gd_get_caps` in `tests/rv32/fixtures/` need these rules.
- A stack frame needs `stack N` in the signature, the bytes of stack the function uses below the entry sp (the default is 0, which allows no frame). sp is tracked as the entry sp plus an offset: it may only be written with that form and an offset in `[-N, 0]` (`addi sp, sp, -16`, `c.addi16sp`), anything else (a load into sp, `add sp, sp, a0`, a lower offset) is `[sp]`. A load or store that is not inside a borrowed range is a stack access when the entailed facts put it in `[sp0 - N, sp0)`, at or above the current sp and aligned to its width (`[load]`, `[store]` otherwise, naming the stack reason after the borrowed-range one). Slots are kept only for addresses written as the entry sp plus a constant: a 4-byte store to such an address makes a slot (the stored register's type); a store that overlaps a slot, or whose address is not of that form, drops it (the latter drops all of them); raising sp drops the slots below the new sp. A `lw` of a slot gives the register the slot's type, so a saved `ra` or `s0` read back after the body is the entry value at the return. At a loop head or a `join` the slots that every forward edge agrees on are kept, except those a backward edge does not bring back unchanged; there is no way to write slots in an annotation. The theorem says that no access is below the current sp (so an interrupt that saves registers below it cannot be hit), and that a stack byte that an instruction moves across the sp, in either direction (raising sp past it, or lowering sp to it from below), may hold any value afterwards, so a slot read back after sp was raised past it and lowered again, and a word read right after sp was lowered to it, is an arbitrary word, whatever the checker does; an instruction whose result has sp above the entry sp or below the bottom of the stack region (`sp0 - N`), as numbers, is not a step (the checker already refuses it, `-N ≤ c ≤ 0`) (U8-5, U8-6; see [trust.md](../isa/trust.md#trusted-rv32), "Accesses below sp"). An address `addi a0, sp, 8` is a value of type `sp0 + d + 8`, and a load or store through it is a stack access too; since unit U22c a call (not a tail call) may lend a callee a range of the frame at or above the current sp (below, after the fields). There is no firmware function that U8 alone proves; `lean/TypedTests/RV32Frame.lean` and `crates/nocompiler-typed/tests/frames/mod.rs` have the hand-written parcels.
- The checker is the Rust twin of the Lean one, rule by rule: it decides the same record, so `checked` means both agree on the examples in `crates/nocompiler-typed/tests/rv32_lean.rs`. It is not a proof: `--export-lean OUT.lean` writes the record as a Lean module (the `Fn` term, the function's `Code` (an image of one segment: `{ segs := [{ base, halves }] }`), `theorem chk : fn.check code = true := by decide +kernel`, `Meets` by `Fn.check_sound`, and, when a witness that the precondition can hold is found, `pre_sat` and `proved`; with none the module has no `pre_sat` and a warning goes to stderr) that the kernel checks. A rejected function still writes its record, as `check code = false`.

#### A closed set of functions (units U9a, U9b)

A function may call another function of the image when every function that is called is checked, and proved, in the same run: give every function of the set, each with its `.ann`, as a repeated `--function SYM --ann FILE.ann`. The functions may be in different sections (flash and IRAM); each is a segment of the image, and the order of the options is the order of the output lines. `tests/rv32/fixtures/` has `realtime_getres.ann` and `monotonic_getres.ann` (flash), which call `esp_system_get_time_resolution` (IRAM, `esp_system_get_time_resolution.ann`):

```sh
nocompiler safe check esp32c61.elf \
    --function realtime_getres  --ann realtime_getres.ann \
    --function monotonic_getres --ann monotonic_getres.ann \
    --function esp_system_get_time_resolution --ann esp_system_get_time_resolution.ann
```

The calls a function makes are found in its instructions (`jal ra`, `c.jal`, `auipc ra` followed by `jalr ra` through the constant it made); each callee's `.ann` signature is what the caller's checker uses at the call (`in` registers, entry constraint, `out` registers, exit constraint, `stack`), so a callee has to be a function with no `take` or `give`, `partial` only when the caller is (unit U23c, below), whose borrows are global variables the caller covers (unit U15b, "A global variable" above) or ranges the caller lends (unit U22a, below), whose parameters are each carried by an `in` register (`in a0: int(x)`) or (unit U22b) by a field the caller lends (below). Callees are checked first, and the callers' tables hold their signatures and regions. A caller's `stack` must cover its own frame down to the current sp plus the callee's `stack` below it (`stack 16` for `realtime_getres`: its frame, whose callee uses none), and sp must be a multiple of 16 at the call. After the call the `out` registers have the callee's types and every other register but sp, gp, tp and s0 to s11 is an unknown word; a caller that needs `ra` after a call saves it in its frame, as the compiler does.

A call may lend the callee a range of an argument borrow (unit U22a, [u22-callee-cap-design.md](../rv32/u22-callee-cap-design.md) (L1)). A callee's borrow over its parameters (`borrow h ↦ bytes[4] rw`), unguarded, without fields and not on the heap, is read at the call with the callee's parameters replaced by the caller's values in the `in` registers; the facts must then put that range inside one borrow of the caller over its parameters (not a `global` line), `rw` for a callee's `rw` (`rw` covers `ro`), and apart from every `global` line of the caller (whose bytes other agents may write at any moment). Two ranges of the callee, one of them `rw`, must be known to be apart. A range lent `rw` holds what the callee left there after the return; the checker records nothing of a borrowed range's contents, so nothing changes in the caller's type. `systimer_hal_init.ann` lends its `h ↦ bytes[4] rw` to the ROM's function of the same name (`systimer_hal_init.rom.ann`, named `rom:systimer_hal_init`, "The ROM" below). Not lent: a range of a `global` line (a callee names the global itself, unit U15b), the caller's stack at a tail call (at a call, unit U22c below), a `rw` range with promised exit fields, and any range to an assumed callee (`--assume`: its signature may borrow only global variables, below). Otherwise the call is `[call]`, at a tail call too (the jump-table entry's `jal zero` is one): "the callee `__call_systimer_hal_init` is lent bytes [h, h + 4) rw at the call, and only a read-only borrow of this function holds it; ...", "... and no argument borrow of this function is known to hold it ...", "..., which is not known to miss this function's global variable bytes [1082167332, 1082167332 + 4) ...", or "... is lent bytes [h, h + 4) and [h + 2, h + 2 + 2), which are not known to be apart, and one of them is read-write ...". A caller that has a `global` line and lends a range needs an entry constraint that keeps them apart (`where 4 ∣ h ∧ (h + 4 ≤ 1082167332 ∨ 1082167336 ≤ h)`).

A call may lend fields too (unit U22b, (L2)). A callee's `ro` borrow may have word fields (`borrow h ↦ bytes[8] ro {0: int(i), 4: int(0x60008000)}`, exit fields none or the entry ones); each field, read at the call, must be a field of the caller at the same address whose expression is equal modulo 2^32 by the facts, inside the lent range and 4-aligned. A callee parameter that no `in` register carries (`i` above) is taken from the caller's field at the address of the first field of the callee whose expression is that parameter (not trusted: the fields, the `in` registers and the entry constraint are checked with it). A call preserving fields must prove each `rw` loan misses all four bytes of every field. At an ordinary or tail call, the caller may instead give up all exit fields (U127, U131). For example, `borrow p ↦ bytes[4] rw {0: int(0)} -> {}` lets a callee borrow the word as `rw` with no exit fields. The callee may require the entry value 0 with that same annotation. A different value fails the call check. If separation cannot be proved, every field value is forgotten on return, including fields outside the loan. Registers still describe values loaded before the call. See [the firmware examples](../rv32/u127.md). `esp_task_wdt_impl_timer_feed.ann` lends `o ↦ bytes[8] ro {0: int(i), 4: int(0x60008000)}` to the ROM's `wdt_hal_*` through their jump-table entries, which lend it on by a tail call (the registers are TIMG0's, the task watchdog's: with TIMG0 or TIMG1 as a parameter the set is `checked` but its Lean check did not end in 600 s); `modem_clock_modem_private_fe_configure.ann` lends the HAL context its field points to. The `[call]` messages: "the callee's parameter `i` is not given by an `in` register as `int(i)`, nor by a field of this function at the address of a field of the callee of type `int(i)` (unit U22b)", "the callee `__call_wdt_hal_feed` is lent bytes [o, o + 8) ro at the call, and the callee's field at + 4 is 1610649600, but this function's field at o + 4 is 1610645504 (mod 2^32)", "... and the callee's field at + 0 (i) is at o + 0, where this function has no field to lend it ...", "... which is read-write and is not known to miss this function's field word at h + 0 ...", and, for a callee's `rw` range with fields, "the callee `__call_wdt_hal_feed` has a signature a call cannot use: it borrows a range that is neither a global variable nor a range a caller can lend (it is read-write and has fields (a range with fields is lent read-only only, unit U22b)); ...". The callee's fields rest on FIELD-1 as the caller's do.

A call may lend a range of the caller's stack (unit U22c, (L3)). A callee's range that, read at the call, is `[sp0 + c, sp0 + c + n)` with `n` a number, at or above the current sp and `c + n ≤ 0` (the frame, `addi a0, sp, 8`), is lent from the stack, `ro` or `rw`, with nothing more asked of it (the stack region misses the `global` lines, the window and the fields). Each field of the callee must be a word of the range at a 4-aligned offset whose slot (a word the function stored there with a known type) has the field's expression modulo 2^32, and a callee parameter that no `in` register carries is taken from that slot as it would be from a field. After the call the slots that a range lent `rw` meets are dropped: the callee may have written them. A tail call lends no range of the stack: the frame is gone at the jump. A callee that may keep the address is not lent the stack (`... and the callee stores a0 at 0x40020654, a word that holds the address of a range it borrows; the address of the stack is not lent to a callee that may keep it (a heuristic, outside the theorem: LEND-1 ...)`, or `... the callee calls `wdt_hal_write_protect_enable`, which stores ...` through a jump-table entry), nor is an assumed callee: the check looks for a store, outside the callee's own stack, of a word whose type mentions a variable of the base of one of its borrows, and is outside the theorem (LEND-1 in [trust.md](../isa/trust.md#trusted-rv32)). `esp_panic_handler_disable_timg_wdts.ann` stores the watchdog contexts `{1, 0x60008000}` and `{2, 0x60009000}` at sp + 0 and sp + 8 of its frame and lends each, `ro` with its two fields, to the ROM's `wdt_hal_*` (`wdt_hal_*.timg.ann`, whose `d` is a word-aligned address from TIMG0's registers to TIMG1's) through their jump-table entries. The `[call]` messages: "the callee `__call_wdt_hal_disable` is lent bytes [...] ro at the call, a range of this function's stack, and the callee's field at + 4 is 1610645504, but this function's slot at sp0 - 20 is 1610649600 (mod 2^32)", "... where this function has no slot (a word it stored there with a known type) to lend it (unit U22c)", "..., a range of this function's stack: the stack is lent at a call, not at a tail call ...", and the one for a callee that may keep the address above. A range of the stack that is below the current sp or reaches above `sp0` is not one: the message is the argument borrow's ("... and no argument borrow of this function is known to hold it ...").

A call that is not in the set is refused with status 1, at the call instruction, rule `[call]`, and the message says why:

```text
realtime_getres: REJECTED realtime_getres+0x16 (0x420058b2): [call] the call goes to `esp_system_get_time_resolution` (0x408002c4), which is not in the closed set: add `--function esp_system_get_time_resolution --ann FILE.ann` so that it is proved in the same run, or `--assume esp_system_get_time_resolution=FILE.ann` to assume its contract (the result is then `proved_assuming`). A call on a path that the facts rule out is accepted without it: if the call is never made (an `assert` on an argument), say so in the entry constraint (`where`), with the bounds of the word (`0 < p ∧ p < 2^32`, not `p ≠ 0`); a comparison (`bltu`, `bge`, ...) tells only of operands inside its window (`0 ≤ x ∧ x ≤ 5`, not `x ≤ 5`)
```

A call that is never made needs no callee (unit U11, [u11-noreturn.md](../rv32/u11-noreturn.md)). When the facts at a point contradict each other (the checker finds a fact whose negation follows), the point is never reached: an edge into it from such a type and the instruction there are accepted without their rules, and the record gives the points that only such edges reach the type `false`. This is how a call to `__assert_func` or `abort` behind an `assert` on an argument is accepted: `check_lock_nonzero` (`bne a0, zero` over the call) with `where 0 < p ∧ p < 2^32` (`check_lock_nonzero.ann`). `int(p)` is a word modulo 2^32, so `where p ≠ 0` alone does not rule out `a0 = 0` (p = 2^32 is a model), unless a borrowed range bounds `p` (`regdma_link_get_config_mode.ann`, `esp_partition_get.ann`: `borrow p ↦ bytes[4] ro` gives `p + 4 ≤ 2^32`). A comparison gives facts too (unit U13, [u13-branch-facts.md](../rv32/u13-branch-facts.md)): `bltu`/`bgeu` say `a < b` or `b <= a` of the words read unsigned, `blt`/`bge` of the words read signed. A register's type is its word modulo 2^32, so a constant is read as its value in the window (`[0, 2^32)` unsigned, `[-2^31, 2^31)` signed: `lui a5, 0xfffff` is -4096 to `blt`), and any other type is read as itself only if it lies in the window: the fact is `¬(window) ∨ a < b`. So an `assert(x <= 5)` that compiles to `bgeu` makes the call dead under `where 0 ≤ x ∧ x ≤ 5` (`esp_mspi_get_io.ann`, the `pmu_*_param_default.ann` files), and not under `where x ≤ 5` (x = -1 is the word 0xffffffff, which `bgeu` does not take) or a signed range; a bounds check `bgeu i, n` before an indexed load bounds the index when the entry constraint puts `i` and `n` in `[0, 2^32)`. The callee is not in the table and nothing is assumed of it; the theorem is `Meets` for the function, which says that the call is never made from an entry state that meets the precondition. An entry constraint that contradicts itself still makes no `proved` (`REJECTED [sig]`, the witness for `pre_sat`).

The ESP32-C61 rev 1.0 ROM function `rom:usb_serial_device_print_is_enabled` uses a fixed pair of stack helpers. Supply `rom:ets_efuse_usb_print_is_disabled` in the same set. The checker reads the save and restore instructions from the ROM automatically and checks them as part of the caller. Its return address must be outside the body, both helper fragments, and the callee's code. See [U27](../rv32/u27-rom-frame.md) for the command and scope. The same helper pair is supported for [two UART polling functions](../rv32/u31-rom-uart.md), [two UART receivers and the transmit channel switch](../rv32/u32-u36-rom.md). Each body is checked against its own ROM bytes. The [U35 flush example](../rv32/u32-u36-rom.md) also checks `rom:uart_tx_flush` calling `rom:uart_serial_tx_flush` with the same helpers. It requires 32 bytes of stack and reports `proved_may_loop`. [U53](../rv32/u48-u60-batch.md#追補) adds two pinned bodies and the `save_4/restore_4` pair. [U66–68](../rv32/u66-u80.md) adds two bodies for the 8/10 and 12 pairs. Calls through `jal t0` outside the fixed frame table remain unsupported.

A non-linking internal `jalr` may use a constant or a single-variable affine expression with at most 16 candidate values. Each destination must pass the edge check. The [short ROM memset contract](../../tests/rv32/fixtures/memset.short.rom.ann) requires 15 writable bytes even for a shorter fill.

For a closed cycle of adjacent stack-neutral tail jumps, supply `#: partial fn NAME [] stack 0` for every member. The checker uses one loop over the entire region and checks each entry separately. The loop head is reported against the first symbol in address order. This form supports register operations, local branches, direct jumps to member entries and returns. It excludes memory operations, additional blocks, linked calls and assumed callees. See [U57](../rv32/u48-u60-batch.md#追補) for layout restrictions.

For a register call or tail call whose destination the instruction scan cannot recover, use a `target` annotation at the instruction (RV32, [U25](../rv32/u25-indirect-design.md)). Supply the callee and its contract with `--function` and `--ann` in the same closed set. For example, this test contract selects `nc_qmul` at byte offset 8.

```text
[at .Lspi_flash_chip_generic_read_reg_8]
#: target nc_qmul
```

The annotation tells the checker which dependency to include. The register type at the instruction must independently give the same destination after the `jalr` offset and low-bit mask. The caller can fix the word loaded from offset 24 of a borrowed table to `0x4200626e` or use `0x4200626f` as in the regression test. Both give the same destination after masking. The proof applies only when that contract holds, including FIELD-1. It says nothing about which callback is installed at boot.

Write a unique symbol name, a ROM symbol with the `rom:` prefix and `--rom` image, or a hexadecimal address such as `0x4200626e`. An unqualified name selects the firmware first. Write `#: target SYMBOL` on its own line inside the instruction's `[at LABEL]` block. A constraint may still use a variable named `target`, including on a continuation line such as `#: target ≤ 5`. Use one target per live indirect call site. A return, an already discovered call, a stop, an unreachable site or a destination supplied only by `--assume` cannot use this annotation. Multiple destinations and computed jumps within the function remain unsupported.

A tail call, a jump without link out of the function (`jal x0` and `c.j` to another function, or `auipc t1` + `jalr x0` through the constant), is checked against the callee's signature like a call, and its target is a callee of the set (or an `--assume` one) like a call's (unit U12, [u12-tail.md](../rv32/u12-tail.md)). The callee returns to this function's caller, so at the jump the frame must be torn down as at a `ret` (`ra`, `sp`, `gp`, `tp`, `s0` to `s11` at their entry values), the callee's `stack` must fit in this function's, and this function's `out` registers and exit constraint must follow from the callee's (`xPortCheckValidTCBMem.ann`: `out a0: int(r) where 0 ≤ r ≤ 1`, the callee's own exit; `flash_init_state.ann`: a call, then the frame torn down, then `jal x0`). An unresolved register jump may stay within the function. The diagnostic identifies the register in that case. If the type alone identifies the target, the checker explains why the instruction scan missed the edge. For a known external tail call found by the scan, the rejection starts with `[call]` and "a tail call (a jump without link out of the function)":

```text
xPortCheckValidTCBMem: REJECTED xPortCheckValidTCBMem+0x0 (0x420057bc): [call] a tail call (a jump without link out of the function): the call goes to `xPortCheckValidListMem` (0x420057a2), which is not in the closed set: add `--function xPortCheckValidListMem --ann FILE.ann` so that it is proved in the same run, or ...
```

The other `[call]` messages are a call into the ROM region (`0x40000000` to `0x407fffff`), a call to the function itself, a call through a register that is not a known constant, a callee whose signature a call cannot use (a capability that is neither a borrowed global variable nor a range a caller can lend, globals that overlap while one is `rw`, a parameter no `in` register carries), a `partial` callee of a total function (unit U23c: "the callee `NAME` is `partial` (its theorem does not say that it returns), so this function must be `partial` too"), a callee global this function does not cover (unit U15b), a range this function cannot lend (unit U22a, below), a callee that never returns (`ensures false`), and a call whose argument types, entry constraint or stack do not follow. Two functions that call each other, a function named twice, and functions whose bytes overlap (two names of one function) are `REJECTED [set] ...` with status 1. If any function of the set is rejected, `safe prove` sends none of them to Lean.

#### Calls to a stop (units U20b and U20c)

A call or jump to a stop at a point the facts allow (unit U20b, [u20-noreturn-design.md](../rv32/u20-noreturn-design.md)) ends that path. The stops are the firmware's `abort` and `__assert_func`, found by name among the ELF's function symbols (`0x40803fc0` and `0x40804036` in `tests/rv32/fixtures/esp32c61.elf`); the ROM functions of the same names are not stops. The instruction is `jal` or `jalr` with `rd` `x0` or `ra` (a call, or a jump the compiler made) whose target is even and outside the function's region. Nothing else is asked of it (not sp, the registers or the arguments: the theorem says nothing of the state at a stop), and what comes after it is not checked, since nothing runs there from this path. The instructions before it are checked as usual, so the frame the path to the stop makes must be inside `stack` (`[sp]` otherwise). The function's theorem is then `MeetsStop ... stops`: every run returns as the signature says, or it reaches the entry of one of the stops it calls. `safe check` adds `; stops NAME@ADDR, ...` inside the parentheses, before the globals and peripheral blocks:

```text
rtc_clk_xtal_freq_get: checked (102 queries, 12765 µs; stops __assert_func@0x40804036; peripheral reads PCR)
```

The `.ann` files `rtc_clk_xtal_freq_get`, `mmu_hal_pages_to_bytes` (`abort`), `pcTaskGetName`, `xTaskGetIdleTaskHandleForCore`, `vPortExitCritical` (with its tail callee `vPortClearInterruptMaskFromISR`) and `prvDeleteTCB.part.0` in `tests/rv32/fixtures/` need this rule. A call that is never made is still accepted as in unit U11, and does not list the stop. Refused:

- A function every path of which ends at a stop (no `ret` and no tail call at a point the facts allow), unless its signature says `ensures false`: `[ret] every path of this function that the facts allow ends at a stop (`__assert_func` (0x40804036)): it never returns, and its signature must say so with `ensures false` (the theorem then says that it never returns)`, status 1, and Lean is not run. `prvDeleteTCB.part.0.ann` has `ensures false`.
- (Unit U20c) A record whose stops miss a stop of a callee it calls: `[call] the callee `NAME` may stop at `STOP` (ADDR), which is not one of this function's stops outside its region; a caller's stops hold its callees'`. The record builder puts the callees' stops in every record, so `safe check` and `safe prove` do not meet this; a stop inside a function's full region is `[set]`.
- A stop named with `--function` or `--assume`: `REJECTED [set] `abort` (0x40803fc0) is a stop: it never returns to its caller ...`, status 1.
- An image in which a stop's name names two function symbols, `[set]`.

### `safe prove ELF --function SYM --ann FILE.ann` (riscv32)

```sh
nocompiler safe prove esp32c61.elf --function nc_sum --ann nc_sum.ann \
    [--function SYM2 --ann FILE2.ann ...] \
    [--target riscv32] [--mem 4G] [--timeout SECS] [--log-dir DIR] [--out ROWS.jsonl] [--ledger OUT.json]
```

proves in Lean that one function of an ELF32 image, or each function of a closed set (above), meets its signature. The arguments are those of `safe check`; one image per run. The Rust checker decides the function first and only as a filter: a function it rejects prints the same `REJECTED` lines as `safe check`, then `NAME: not proved (the Rust checker rejects it; Lean was not run)`, and exits 1. For an accepted one the module of `safe check --export-lean` is written (its `def code` is built from the ELF's parcels, so the theorem is about the bytes in the image) and run by the one Lean job of `safe prove` (`lake env lean`, the memory limit `--mem` or `KERNEL_MEM`, `--timeout` or `KERNEL_TIMEOUT`; on macOS Lean's own `-M`). Before Lean runs, `safe prove` looks for a witness that the precondition can hold (`rv32::witness`): a valuation of the parameters satisfying the entry constraint and the borrowed ranges, an `sp` and an `ra`. If there is none the output is `NAME: REJECTED [sig] the precondition has no satisfying assignment found (WHY)` and `NAME: not proved (the precondition cannot hold; Lean was not run)`, status 1: whatever Lean proved would hold vacuously. Otherwise the module states, for every meaning `T` of the signature's tokens,

```lean
theorem meets (T : NoCompiler.RV32.TokEnv) :
    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig := fn.check_sound code T chk

theorem pre_sat (T : NoCompiler.RV32.TokEnv) :
    ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),
      NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧
        (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧
        NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=
  fn.pre_sat code T chk wit (by decide +kernel)
```

(`Protected` says that no byte the run may write, that is the read-write borrowed ranges, the stack region, the peripheral window and (unit U15a) the constant ranges, read-only ones included, is a code byte: with a read-write borrow, a `where` that puts the range over the function's code makes `safe prove` print `REJECTED [sig] the precondition has no satisfying assignment found (... apart from each other and from the code ...)`. Since unit U14a the precondition also keeps every borrowed range and the stack region off the peripheral window `0x60000000..0x600CFFFF`, so an `.ann` that gives a peripheral register as a borrowed range, such as `borrow 1611352064 ↦ bytes[80] ro`, gets the same `[sig]` line (`... and every range off the peripheral window`); `safe check` still says `checked` for it. See docs/isa/trust.md, "The peripheral window".) and `theorem proved`, their conjunction, from `theorem chk : fn.check code = true := by decide +kernel` and the witness `def wit`, in the namespace `RV32Prove.fn_<sym>`. The result is `proved` only if all of these hold: the module text passes an audit (no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `macro`, `syntax`, `elab`, `run_cmd`, `initialize`, `set_option`; exactly the theorems `chk`, `meets`, `pre_sat` and `proved` as written above), Lean reports no error, and `Lean.collectAxioms` of `RV32Prove.fn_<sym>.proved` is a subset of `propext`, `Classical.choice`, `Quot.sound`. Otherwise the line is `NAME: NOT PROVED (RESULT): FIRST ERROR LINE` with `RESULT` one of `audit-failed`, `not-proved`, `lean-error`, `heartbeats`, `timeout`, `out-of-memory`, and the status is 1.

```text
nc_sum: proved (theorem RV32Prove.fn_nc_sum.proved; axioms propext, Classical.choice, Quot.sound; 2.5 s)
```

For a set (two or more functions) the module is one, `RV32Prove.set_<first function>`, with the image of all the segments, `theorem disjoint : code.Disjoint = true`, `theorem chk : Prog.ok code prog = true` and for each function `meets_i`, `pre_sat_i` and `proved_i` (about its full region, `fn_i.fullDom`: its own parcels and its callees'), and `proved` for all of them; Lean runs once and every function gets its own line, with the same theorem and time:

```text
realtime_getres: proved (closed set of 3: realtime_getres, monotonic_getres, esp_system_get_time_resolution; calls esp_system_get_time_resolution; theorem RV32Prove.set_realtime_getres.proved; axioms propext, Classical.choice, Quot.sound; 7.4 s)
monotonic_getres: proved (closed set of 3: ...; calls esp_system_get_time_resolution; theorem ...; 7.4 s)
esp_system_get_time_resolution: proved (closed set of 3: ...; theorem ...; 7.4 s)
```

No callee is assumed (the ledger has `callees_assumed: []` and, for each function, the callees proved with it in `callees_proved`); what a call means is in [trust.md](../isa/trust.md#a-closed-set-of-functions-unit-u9b-2026-12-04). A function that calls nothing and is given alone is proved as before.

A callee can be assumed instead of proved (unit U9c): `--assume SYM=FILE.ann` (repeatable; `SYM` is the callee's function symbol, `FILE.ann` holds its signature in the same format as a function's `.ann`, and anything after the header is ignored). It is a separate option from `--function`/`--ann` so that the pairing of those is unchanged. `safe check` accepts it too and prints `; assumes ...` after `checked`.

```text
$ nocompiler safe prove esp32c61.elf --function realtime_getres --ann realtime_getres.ann \
      --assume esp_system_get_time_resolution=esp_system_get_time_resolution.ann
realtime_getres: proved_assuming (assumes esp_system_get_time_resolution@0x408002c4: fn esp_system_get_time_resolution [] out a0: int(1000) stack 0; theorem RV32Prove.set_realtime_getres.proved; axioms propext, Classical.choice, Quot.sound; 2.3 s)
```

With two or more proved functions the `proved set of N: ...; calls ...` part of the closed-set line follows the assumption list.

(Unit U20c) A callee may stop: a function's stops are the ones it calls at a live point and those of every callee in its table (of the set or assumed), so a caller of `vPortExitCritical` lists `__assert_func` too. An assumed callee may stop when its screen reaches a call or jump to a stop (`jal`, or `auipc` then `jalr` through the same register): the path ends there, the callee's stops are the ones the screen reaches, and the output shows them after its signature, as in `assumes rtc_clk_xtal_freq_get@0x40800d6a: fn rtc_clk_xtal_freq_get [] out a0: int(r) where r = 40 stack 16 (stops __assert_func@0x40804036)`. The module's hypothesis is then `MeetsStop` with those stops. A callee that tail-calls (`vPortExitCritical`) is still refused by the screen.

A function with stops (unit U20b, "Calls to a stop" above) is `proved_may_stop`, exit code 0, with its stops by name and address first in the parentheses; the module defines `def stops` (`def stops_i` in a set), its `meets` and `proved` state `MeetsStop ... stops`, and the audit pins the list to the record's. The other functions of the set keep `proved`, which still means that every run returns. `--out` rows have `result: proved_may_stop` and `stops` (`name`, `address`); the ledger entry has `status: proved_may_stop` and the same `stops`. With an assumed callee the word stays `proved_assuming`, and the stops are listed the same way; an assumed callee's entry of `assumes` (`callees_assumed` in the ledger) has its `stops`. What it rests on (ABORT-1: a stop never comes back) is in [trust.md](../isa/trust.md#stops-units-u20a-u20b-and-u20c-decided-2026-12-07).

```text
rtc_clk_xtal_freq_get: proved_may_stop (stops __assert_func@0x40804036; peripheral reads PCR; theorem RV32Prove.fn_rtc_clk_xtal_freq_get.proved; axioms propext, Classical.choice, Quot.sound; 2.5 s)
```

(Unit U23b) A function whose signature is `partial` may have loops that never end, such as a loop that waits for a peripheral register. Its loop heads need no `decreases`, and the Lean checker does not ask a backward edge to lower a measure (`edgeOk0`). Its module states `MeetsP ... stops` (`stops` is `[]` when it calls no stop) through `Fn.check_soundP` (`Prog.soundP` in a set): every finite prefix of every run is safe, and a run that leaves the function returns as the signature says or is at a stop, but a run need not end. The audit pins `isPartial := true` in `def sig` and `MeetsP` in `meets` and `proved`, and refuses a total function stated as `MeetsP` and a `partial` one stated as `Meets`. Before Lean, the Rust checker asks that from every point the facts allow a return, a tail call or a stop can be reached, unless the signature says `ensures false` (`REJECTED [ret] ... no return, tail call or stop is reachable ...`); this is a check against a vacuous result, outside the theorem ([trust.md](../isa/trust.md#results-that-may-not-terminate-units-u23a-and-u23b-decided-2026-12-09)). The result is `proved_may_loop`, exit code 0, with the loop heads without `decreases` by function, offset and address first in the parentheses (`loops NAME+0xOFF@0xADDR`, before the stops); `safe check` prints the same `loops ...` part. `--out` rows have `result: proved_may_loop` and `loops` (`function`, `offset`, `address`); the ledger entry has `status: proved_may_loop` and the same `loops`. Which word wins when several apply: `proved_assuming`, then `proved_may_loop`, then `proved_may_stop`, then `proved`; a `partial` function with an assumed callee stays `proved_assuming` and still lists its loops. The other functions of a set keep their own word.

(Unit U23c) A `partial` function may call or tail-call a `partial` callee, of the set or assumed; a total function may not (`REJECTED [call] ... the callee `NAME` is `partial` ... so this function must be `partial` too`, status 1), since its theorem says that it returns. The caller's proof uses the callee's `MeetsP` (`Prog.okAS` decides the gate). The caller's `loops` lists, after its own heads, `via NAME` for each `partial` callee in its table (`loops via __call_ets_delay_us`), and its `--out` row and ledger entry have `partial_callees` (the names). A ROM jump-table entry (`__call_ets_delay_us`) takes its implementation's signature, `partial` included, so a function that calls a `partial` ROM function through the table is `partial` too. An assumed callee may have a `partial` signature: the module's hypothesis is then `MeetsP` for each `partial` assumed callee and `MeetsStop` (with its stops, possibly none) for the others (`hA : ∀ p ∈ assumed, if p.2.1.isPartial then MeetsP ... else MeetsStop ...`, through `Prog.soundAL`), and for such a callee the screen accepts a load at a constant address or a CSR read inside a loop (a waiting loop such as `ets_delay_us`'s); every other item of the screen, the reachable `ret` from every reachable instruction included, still applies. A set with no `partial` assumed callee gets the same module as before. For example, the ROM's `ets_delay_us` (its loop reads `mcycle`, in the CSR read table since unit U23c) proves as `proved_may_loop` in a closed set with `rtc_dig_clk8m_enable`, or is assumed:

```text
$ nocompiler safe prove esp32c61.elf --rom esp32c61_rev100_rom.elf --function rtc_dig_clk8m_enable --ann rtc_dig_clk8m_enable.ann --function ets_delay_us --ann ets_delay_us.ann
rtc_dig_clk8m_enable: proved_may_loop (loops via __call_ets_delay_us; closed set of 3: rtc_dig_clk8m_enable, ets_delay_us, __call_ets_delay_us; calls __call_ets_delay_us; rom esp32c61_rev100_rom.elf sha256 c4ee94d3...; peripheral reads LP_CLKRST; peripheral writes LP_CLKRST; theorem RV32Prove.set_rtc_dig_clk8m_enable.proved; axioms propext, Classical.choice, Quot.sound; 12.8 s)
ets_delay_us: proved_may_loop (loops ets_delay_us+0x10@0x4001bf80; closed set of 3: ...)
__call_ets_delay_us: proved_may_loop (loops via ets_delay_us; closed set of 3: ...)
```

```text
spi_flash_hal_gpspi_poll_cmd_done: proved_may_loop (loops spi_flash_hal_gpspi_poll_cmd_done+0x2@0x40801fa2; peripheral reads SPI2; theorem RV32Prove.fn_spi_flash_hal_gpspi_poll_cmd_done.proved; axioms propext, Classical.choice, Quot.sound; 1.7 s)
```


`proved_assuming` is a different word from `proved`: it means "if each listed callee, run on its own bytes, meets its listed signature". Nothing checks that; the exit status is 0 as for `proved` (the caller named the assumption), so a script that must not rely on an assumption has to look for the word. Every function of the run gets the word and the whole list, because one theorem states them all under one hypothesis. `--out` rows have `result: proved_assuming` and `assumes` (`name`, `address`, `signature`, `bytes`). The ledger entry has `status: proved_assuming` and `evidence.callees_assumed` with the same objects (`callees_proved` lists only the callees proved in the run). The meaning, the theorem text and what the contract may get wrong are in [trust.md](../isa/trust.md#an-assumed-callee-proved_assuming-unit-u9c-2026-12-04).

Before anything is proved an assumed callee is refused (`NAME: REJECTED [assume] ...`, status 1; Lean is not run) if its bytes are not in the ELF (a ROM function without `--rom`), if it is also named as a function of the set, if the instruction scan finds no call to it in the set, if its signature borrows a range that is not a global variable (unit U22a, design question 5: a call lends ranges only to a callee whose bytes the run checks, since the screen sees only constant addresses; `` REJECTED [assume] it borrows a range that is not a global variable; an assumed callee may borrow only global variables ... ``), or if the Rust screen (`rv32::assume::screen`) finds, in its disassembly, an instruction that does not decode, a CSR instruction the checker has no rule for (one that reads a CSR outside `csrRead`, unit U19b, or writes one other than `mintthresh`, unit U19c) or a CSR read inside a loop (every read is an arbitrary word, so a loop that waits on one may never end), a call or a jump through a register other than `ret`, a branch or jump out of the symbol (or control running off its end), no reachable `ret`, a reachable instruction from which no `ret` is reachable, a load or store at a constant address in the peripheral window `0x60000000..0x600CFFFF` that the model has no step for (anything but a 4-aligned `lw` of a word of the window, or a 4-aligned `sw` of a word apart from every block of `ioDeny`), a load or store at any other constant address that is not inside the constant-range borrows of the callee's signature (its `global` lines, or `borrow N ↦ ..` with numbers), byte by byte, inside a `rw` one for a store, and aligned to its width (unit U15d), a load at a constant address, of the window or of a global, inside a loop (between a backward branch or jump and its target: every such read is an arbitrary word, so a loop that waits on one may never end; globals since U15d), or an instruction that writes gp (unit U15d, as `[gp]`; the message says "writes gp; gp is never written (interrupt handlers address global variables from it), in an assumed callee as in a checked function"). gp is a constant when the callee's signature has `in gp: int(N)`; an access from gp without that clause is refused. Since U15d `spi_flash_op_lock.ann` with `--assume vTaskSuspendAll=FILE.ann`, where `FILE.ann` has no `global uxSchedulerSuspended rw`, is refused (`vTaskSuspendAll: REJECTED [assume] the 4-byte load at 0x4200c0a0 (+0x4) reads 0x40809000, but the byte at 0x40809000 is in no global variable of the signature ...`; before it, the result was `proved_assuming`, true and empty since the callee writes a global its contract does not name); with the fixture's `vTaskSuspendAll.ann` it is `proved_assuming`. Since unit U14d a callee that only reads the window, or writes it outside `ioDeny`, is not refused: the model has a step for those accesses (U14a), so its contract can hold. `get_act_hp_dbias.ann` with `--assume efuse_hal_blk_version=efuse_hal_blk_version.ann` (a callee that reads one EFUSE0 word twice) is `proved_assuming`, and the closed set of the two is `proved`; `apm_hal_enable_ctrl_filter_all` (a `sw` into HP_APM) is refused: `REJECTED [assume] the 4-byte store at 0x42008d70 (+0x8) writes 0x600990c4, in the peripheral window, but HP_APM [0x60099000, 0x6009a000) is a block no store may write (ioDeny): ...` (before unit U21a this example was `esp_cache_err_clear_active_err`, whose CACHE word U21a opened). A constant address is one made by `lui`, `auipc`, and `addi` or `add` of known constants along the paths from the entry (where paths meet, only the constants they agree on). The message names the instruction and repeats what the screen checks. The screen is a heuristic on the disassembly: it is not a proof, and a callee that passes can still break its contract (an access to the window or to a global through a pointer or an address read from memory, a loop whose exit depends on a value read once before it, and an access on a path where the constants disagree are not seen). A value that is not `SYM=FILE.ann` is status 3.

`proved` is a different word from `checked` on purpose: `checked` is the Rust checker alone, with no Lean. `--out` appends the JSON row (`file`, `function`, `target`, `theorem`, `result`, `seconds`, `peak_kb` (Linux only), `axioms`, `returncode`, `error`, and, for a function sent to Lean, `globals`: `reads` and `writes`, the reported global variables, unit U15d, and `peripherals`: `reads` and `writes`, the reported blocks, unit U14d). `--log-dir` keeps Lean's log and the module (`rv32_fn_<sym>.log`, `rv32_fn_<sym>.lean`; `rv32_set_<sym>.*` for a set, named after the first function). `--out` has one row per function. `--ledger` writes the ledger of the other targets for these functions, one entry each: `status` is `proved`, `checked` (Lean did not prove it) or `rejected` (the Rust checker rejects it, or no entry state satisfies the precondition), with `kernel`, `globals` and `peripherals` (as in the row, for a function sent to Lean) and, for `proved`, `evidence` (the theorem, its axioms, `callees_assumed: []`). `--ledger-from` is refused for riscv32 (status 3): it rebuilds a ledger from RV64 and AArch64 results. What a `proved` result assumes is in [the RV32 section of trust.md](../isa/trust.md#trusted-rv32).

Output is one line: `nc_sum: checked (N queries, T µs)`, or `nc_sum: REJECTED nc_sum+0x12 (0x42006266): [load] why` for each rejected instruction, with the offset from the function's start, the address and the rule: `sig` and `struct` (the signature or the record leaves the profile), `points`, `profile` (an instruction outside it), `target` (a branch outside the function), `edge` (the next point's type does not follow, or a variable that may not be rebound would be), `call` (a call that the call rule refuses, above), `sp` (sp written other than as the entry sp plus an offset), `rank` (a backward edge that is not to a loop head, or does not lower its measure; for riscv32, a backward edge into a shared tail that cannot reach it again needs no loop, unit U16: the record lists the points reachable from its target as a tail, and an edge that leaves a tail is `rank` too), `load` (outside the borrowed ranges, or misaligned), `ret` (a kept register is not restored, the `out` registers or exit constraint do not hold), `annotation` (no record can be made from the `.ann`: with a line, it is invalid input).

`equiv check` and `equiv infer` accept RV64 linked `FILE:ENTRY:SIZE` ranges, with decimal or `0x` numbers. `equiv prove` takes two `FILE.s[:FUNCTION]` inputs and accepts `--target` for ambiguous assembly.

### The ROM: `--rom ROM.elf` (riscv32, unit U17a)

`safe check` and `safe prove` take `--rom ROM.elf`, the ELF of the ESP32-C61 mask ROM. Only `esp32c61_rev100_rom.elf` of esp-rom-elfs 20260528 is accepted, by its sha256 (`tests/rv32/fixtures/esp32c61_rev100_rom.elf`); any other file is status 3 (`ROM.elf: [rom] sha256 ... is not that of esp32c61_rev100_rom.elf (c4ee…), the only ROM image accepted`). With it:

- A `--function` or `--assume` name the image has no function of (the firmware's names for ROM functions are absolute symbols) is read from the ROM image: `--function Cache_Get_Line_Size --ann Cache_Get_Line_Size.ann` proves the ROM's implementation, `--assume Cache_Get_Line_Size=FILE.ann` assumes it. Without `--rom` such a name is status 3, and the message says to give the ROM image.
- Firmware calls a ROM function through the ROM's jump table (`__call_IMPL`, one `jal zero, IMPL` each). A call to an entry whose implementation is in the set or assumed adds the entry to the set with the implementation's signature; it gets a line of its own after the functions given, and is listed in the set. A call to an entry whose implementation is not in the set is `[call]`, and the message names the implementation to add.
- (Unit U22a, design question 7 (a)) `rom:NAME` names the ROM's function `NAME` where the firmware has a function of the same name too: `--function rom:systimer_hal_init --ann systimer_hal_init.rom.ann` proves the ROM's `systimer_hal_init` (0x4001ff98), which the firmware's `systimer_hal_init` calls through the jump-table entry `__call_systimer_hal_init`; `--assume rom:NAME=FILE.ann` likewise. The output line, the set and the ledger keep the prefix (`rom:systimer_hal_init: proved (closed set of 3: systimer_hal_init, rom:systimer_hal_init, __call_systimer_hal_init; ...`), and the `.ann` header names `NAME` without it. A call to an entry whose implementation shares its name with a firmware function says to add `rom:NAME`. `rom:` without `--rom` is status 3 (`` `rom:systimer_hal_init` names the function `systimer_hal_init` of the ROM image: give the ROM image, `--rom esp32c61_rev100_rom.elf` ``), and so is a name the ROM image has no symbol of.
- `software_reset` and `software_reset_cpu` (and their entries) reset the chip and never return on it: naming one is `REJECTED [set] ... resets the chip` (status 1), and a call to one is `[call]`.
- (Unit U17b) A `global SYM ro|rw` line may name an object of the ROM image, in a ROM function's `.ann` (looked up in the ROM image only) and in a firmware function's (looked up in the ROM image when the firmware has no object of that name in a section). An object in the ROM's data `0x4084E670..0x40850000` may be `rw` only if all its bytes are at or above `0x4084F5C8` (`dram0_rtos_reserved_start`; below it is heap after start-up), and an object in the mask ROM outside its code (`__clz_tab`) is `ro` only; anything else of the ROM image is refused, and so is a firmware absolute symbol of the name at another address than the ROM object. Status 3, for example `` `global g_offset_of_active_bootloader rw`: g_offset_of_active_bootloader [0x4084e67c, 0x4084e680) is ROM data below 0x4084f5c8 (dram0_rtos_reserved_start), which ESP-IDF gives to the heap after start-up, so a store there would write the heap: `ro` only ``. `esp_clk_cpu_freq.ann` names `s_ticks_per_us ro` for its call to `ets_get_cpu_frequency`, whose `.ann` names it too (docs/isa/trust.md, "Global variables"). `__global_pointer$` in a ROM function's `.ann` is the firmware's symbol.
- A result whose image holds ROM bytes says `; rom esp32c61_rev100_rom.elf sha256 c4ee…` (`safe check`) or `rom esp32c61_rev100_rom.elf sha256 c4ee…; ` (`safe prove`), and the row and the ledger entry's `evidence` carry `rom` (`file`, `name`, `sha256`). It rests on the chip's ROM holding those bytes, ROM-1 of [trust.md](../isa/trust.md#the-rom-unit-u17a-decided-2026-12-06).

```text
$ nocompiler safe prove esp32c61.elf --rom esp32c61_rev100_rom.elf \
      --function cache_hal_get_cache_line_size --ann cache_hal_get_cache_line_size.ann \
      --function Cache_Get_Line_Size --ann Cache_Get_Line_Size.ann
cache_hal_get_cache_line_size: proved (closed set of 3: cache_hal_get_cache_line_size, Cache_Get_Line_Size, __call_Cache_Get_Line_Size; calls __call_Cache_Get_Line_Size; rom esp32c61_rev100_rom.elf sha256 c4ee94d3…; theorem RV32Prove.set_cache_hal_get_cache_line_size.proved; axioms propext, Classical.choice, Quot.sound; 12.7 s)
Cache_Get_Line_Size: proved (closed set of 3: ...; rom ...; theorem ...; 12.7 s)
__call_Cache_Get_Line_Size: proved (closed set of 3: ...; calls Cache_Get_Line_Size; rom ...; theorem ...; 12.7 s)
```

## Exit codes

| Command | 0 | 1 | 3 | Other |
| --- | --- | --- | --- | --- |
| `safe check` | accepted, or the requested proof succeeded | rejected, or the requested proof was not established | invalid input, artifact I/O error, riscv32 typed assembly text or flags that do not apply to riscv32, a riscv32 `.ann` that does not parse | **2** `--function`/`--ann` with another target |
| `safe prove` | the selected proofs succeeded (riscv32: `proved`, `proved_assuming`, `proved_may_stop`, `proved_may_loop`) | a proof was not established, or (riscv32) the Rust checker rejects the function or no entry state satisfies the precondition | unreadable source, unknown function, result-file error, riscv32 typed assembly text, riscv32 without `--function` and `--ann`, a riscv32 `.ann` that does not parse, `--ledger-from` for riscv32 | **2** `--function`/`--ann`/`--target` with another target, or more than one riscv32 image |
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
- JSON Lines, one row per function; `result` holds the proof or the failure. For riscv32 one line of text as above (`--out` for the row).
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

### RV32 batch variants and cycles (U66–80)

For a ROM member, `--variant ROOT=SUFFIX` tries `NAME.SUFFIX.rom.ann` before
`NAME.SUFFIX.ann`, then the regular ROM and bare annotations. The suffix applies
to that root and its dependencies. [Examples and contract limits](../rv32/u66-u80.md).

A static cycle stays in `static_cycles` even if a contract rules out its recursive
calls. Batch can reuse such a cut when discovering a caller's dependencies.
It checks the original instructions again for the whole candidate set.
`omitted_cyclic_dependencies` marks successful cuts. On failure, `after_cycle_cut`
can show the next rejection while the primary diagnostic preserves the cycle.

### RV32 ROM roots and contract families (U81–89)

With `--rom ROM.elf --rom-roots`, batch selects the ROM implementation
entries instead of the firmware roots. This conflicts with `--function`.
The firmware ELF remains a positional argument. The JSON field `roots`
and the HTML heading distinguish `firmware`, `rom`, and `selected`.
In ROM-root mode a bare `NAME.ann` belonging to a firmware namesake is
skipped. Use `NAME.rom.ann` to select a ROM contract explicitly.
Supplying contracts can still change which callers pass, since their
arguments must match the supplied register types.

A family can have multiple nonempty components of ASCII letters, digits,
underscores or hyphens. For example, `--variant fstat=all-fd.tail8` tries
`all-fd.tail8`, then `tail8`, then the ordinary contract, in that order
for each member. A variant file for the uniquely named canonical root can
be selected even when the static call graph contains a cycle. A variant
present only on dependencies still requires a resolvable static closure.
If the static closure fails, a variant can also try
the supplied root and its supplied direct callees. If that fails and no
repairs were requested, batch starts with the supplied root and adds
one supplied callee at a time at rejected static call sites (up to 64
checks). This can recover a transitive dependency even when another
direct call is dead. A failed search does not establish reachability.
The checker must
establish that every omitted call is unreachable under these contracts.
See [the firmware and ROM runs](../rv32/u81-u89.md).
