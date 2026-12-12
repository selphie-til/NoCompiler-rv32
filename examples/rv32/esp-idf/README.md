# ESP32-C61 fixture project

A minimal ESP-IDF v6.1.1 project for the ESP32-C61. CI builds it and produces a real firmware ELF. NoCompiler's Rust tests read that ELF to exercise the `--target riscv32` path on code the ESP-IDF toolchain actually emitted, instead of hand-written assembly.

Nothing here runs on the NoCompiler build machines. There is no ESP-IDF or Docker locally, so the ELF comes only from CI.

## What is in the project

`main/nc_targets.c` has three small, non-inlined, externally visible functions that take and return 32-bit values:

| Function | Section | Why it is a good proof target |
| --- | --- | --- |
| `int32_t nc_sum(const int32_t *p, uint32_t n)` | `.flash.text` | Loop over memory. Needs a bounds precondition. |
| `int32_t nc_qmul(int32_t a, int32_t b)` | `.flash.text` | Q16.16 multiply through a 64-bit intermediate (`mul`, `mulh`). |
| `int nc_pixel_index(int x, int y)` | `.iram0.text` (`IRAM_ATTR`) | 5x5 LED matrix index, returns -1 out of range. Branches only. |

`main/main.c` calls them through volatile function pointers so they are not inlined or garbage-collected.

`sdkconfig.defaults` selects `-Os` and leaves Zcmp off. Each option is cited there. The compiler's default ISA for ESP32-C61 in v6.1.1 is `rv32imac_zicsr_zifencei_zaamo_zalrsc`. The `a` and Zicsr parts do not appear in the nc_* code, which is checked below.

## How CI builds it

`.github/workflows/rv32-fixture.yaml` runs on pull requests that touch this directory or the workflow, and on manual dispatch. It runs in the `espressif/idf:v6.1.1` container, sources `$IDF_PATH/export.sh`, then runs `idf.py set-target esp32c61 && idf.py build` and `./make-fixture.sh`.

`make-fixture.sh` fails the job unless:

1. `sdkconfig` has target `esp32c61`, `-Os`, and Zcmp off.
2. The real compile command of `main/*.c` (response files expanded) has exactly `-march=rv32imac_zicsr_zifencei_zaamo_zalrsc` and `-Os`.
3. Each `nc_*` symbol is in the stripped ELF, at `0x408xxxxx` (IRAM) for `nc_pixel_index` and `0x42xxxxxx` (flash) for the others, and the ELF has `.iram0.text` and `.flash.text`.
4. Every instruction in `objdump -M no-aliases --disassemble=nc_*` is in the RV32I, M or C list written in the script. Zcb, Zcmp, Zba, Zbb, A, Zicsr, `fence`, `ecall`, floating point and unknown words all fail. The `-march` check alone would not catch these, because the flag allows A, Zicsr and Zifencei.

On success it uploads the artifact `esp32c61-fixture` with two files:

- `esp32c61.elf`: the app ELF with `--strip-debug` applied. The symbol table is kept.
- `esp32c61.txt`: sections headed `== name ==`, in this order: provenance (image, source commit, `idf.py`, gcc and objdump versions), selected `sdkconfig` lines, effective `-march` and `-O` per source, expanded compile flags, `readelf -A`, `readelf -W -h -S -s`, the `nm` lines for `nc_*`, the disassembly of each `nc_*` function, and the gate result ending in `PASS`.

On failure it uploads `esp32c61-fixture-failed` (the text file only, ending in the failed check). Do not commit that one.

## Where the committed copy lives

Download the artifact from a green run and commit its two files as:

- `tests/rv32/fixtures/esp32c61.elf`
- `tests/rv32/fixtures/esp32c61.txt`

The Rust tests (Phase 3) will read the ELF and compare against the text file. Regenerate and commit both together whenever this directory changes, so the pair always comes from one run.

## Not verified yet

- The first CI run is the first time this project has been built. Option names come from the v6.1.1 sources, but nothing has been built locally.
- The text parsing in `make-fixture.sh` was tested against a fake objdump with the layout I expect from GNU binutils. If the real output differs, the gate fails loudly (no instructions parsed, or an unknown mnemonic) rather than passing.
- The size of the stripped ELF is unknown until the first run.
