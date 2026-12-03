#!/usr/bin/env bash
# Turn a finished ESP-IDF build of this project into the NoCompiler fixture.
#
# Run it from this directory after `idf.py set-target esp32c61 && idf.py build`,
# in a shell where ESP-IDF's export.sh has been sourced (so riscv32-esp-elf-* and
# python3 are on PATH).
#
#   ./make-fixture.sh [OUT_DIR]        # default OUT_DIR: fixture-out
#
# Output:
#   OUT_DIR/esp32c61.elf   app ELF, debug info stripped, symbol table kept
#   OUT_DIR/esp32c61.txt   provenance, effective flags, readelf, objdump of nc_*, gate result
#
# The script exits non-zero if the nc_* code is not plain RV32IMC. Checks, in order:
#   1. sdkconfig: target esp32c61, -Os, Zcmp off.
#   2. The -march in the real compile command of main/*.c (response files expanded)
#      is exactly rv32imac_zicsr_zifencei_zaamo_zalrsc and the optimization flag is -Os.
#      This is the string ESP-IDF v6.1.1 picks for ESP32-C61 without Zcmp
#      (components/soc/project_include.cmake). It still allows A, Zicsr and Zifencei,
#      so it is only a configuration check. Check 4 is what enforces IMC.
#   3. Each nc_* symbol exists in the stripped ELF, in the expected memory region
#      (IRAM 0x408xxxxx for nc_pixel_index, flash 0x42xxxxxx for the rest), and the
#      ELF has both .iram0.text and .flash.text.
#   4. Every instruction of every nc_* function, disassembled with
#      `objdump -M no-aliases` (canonical mnemonics only), is in the RV32I, M or C
#      list below. Anything else fails, including Zcb/Zcmp/Zba/Zbb/Zbs instructions
#      (c.zext.b, c.lbu, cm.push, cm.pop, sh1add, min, ...), A instructions
#      (amo*, lr.w, sc.w), csr*, fence*, ecall, floating point and unknown words.
set -euo pipefail

PFX=${TOOLCHAIN_PREFIX:-riscv32-esp-elf-}
EXPECTED_MARCH=rv32imac_zicsr_zifencei_zaamo_zalrsc
EXPECTED_OPT=-Os
# Function and the address prefix its section must have (nm prints 8 lowercase hex digits).
FUNCS="nc_sum nc_qmul nc_pixel_index"
region_of() { case "$1" in nc_pixel_index) echo 408 ;; *) echo 42 ;; esac; }

# RV32I (no ecall, fence, csr), M, and RV32C as printed by `objdump -M no-aliases`.
ALLOWED="lui auipc jal jalr beq bne blt bge bltu bgeu lb lh lw lbu lhu sb sh sw
 addi slti sltiu xori ori andi slli srli srai add sub sll slt sltu xor srl sra or and ebreak
 mul mulh mulhsu mulhu div divu rem remu
 c.addi4spn c.lw c.sw c.nop c.addi c.jal c.li c.addi16sp c.lui c.srli c.srai c.andi
 c.sub c.xor c.or c.and c.j c.beqz c.bnez c.slli c.lwsp c.jr c.mv c.ebreak c.jalr c.add c.swsp"

OUT=${1:-fixture-out}
ELF_BUILT=build/nocompiler_fixture.elf
mkdir -p "$OUT"
ELF="$OUT/esp32c61.elf"
TXT="$OUT/esp32c61.txt"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

cp "$ELF_BUILT" "$ELF"
"${PFX}strip" --strip-debug "$ELF"
: > "$TXT"

section() { printf '\n== %s ==\n' "$1" >> "$TXT"; }
fail() {
  printf '\nGATE FAILED: %s\n' "$*" >> "$TXT"
  echo "make-fixture: $*" >&2
  exit 1
}

section "provenance"
{
  echo "target: esp32c61"
  echo "image: ${FIXTURE_IMAGE:-unknown}"
  echo "source commit: ${GITHUB_SHA:-unknown}"
  echo "idf.py: $(idf.py --version 2>&1 | sed -n 1p || true)"
  echo "gcc: $("${PFX}gcc" --version | sed -n 1p)"
  echo "objdump: $("${PFX}objdump" --version | sed -n 1p)"
  echo "stripped with: ${PFX}strip --strip-debug"
} >> "$TXT"

# 1. sdkconfig
section "sdkconfig (selected lines)"
grep -E '^(CONFIG_IDF_TARGET=|CONFIG_COMPILER_OPTIMIZATION_SIZE=|CONFIG_COMPILER_ENABLE_RISCV_ZCMP=|# CONFIG_COMPILER_ENABLE_RISCV_ZCMP )' sdkconfig >> "$TXT" || true
grep -qx 'CONFIG_IDF_TARGET="esp32c61"' sdkconfig || fail "sdkconfig target is not esp32c61"
grep -qx 'CONFIG_COMPILER_OPTIMIZATION_SIZE=y' sdkconfig || fail "sdkconfig does not select -Os"
if grep -qx 'CONFIG_COMPILER_ENABLE_RISCV_ZCMP=y' sdkconfig; then fail "Zcmp is enabled in sdkconfig"; fi

# 2. effective compile flags of main/*.c
python3 - "$TMP/flags.tsv" "$TMP/flags.full" <<'PY'
import json, os, shlex, sys

out_tsv, out_full = sys.argv[1:3]
wanted = {os.path.realpath(os.path.join("main", n)) for n in ("main.c", "nc_targets.c")}

def expand(tokens, base):
    # ESP-IDF v6 puts most flags in response files (@".../build/toolchain/cflags").
    res = []
    for t in tokens:
        if t.startswith("@"):
            p = t[1:]
            if not os.path.isabs(p):
                p = os.path.join(base, p)
            with open(p) as f:
                res += expand(shlex.split(f.read()), base)
        else:
            res.append(t)
    return res

rows, full = [], []
for e in json.load(open("build/compile_commands.json")):
    path = os.path.realpath(os.path.join(e.get("directory", "."), e["file"]))
    if path not in wanted:
        continue
    toks = e["arguments"] if "arguments" in e else shlex.split(e["command"])
    toks = expand(toks, e.get("directory", "."))
    march = [t for t in toks if t.startswith("-march=")]
    opt = [t for t in toks if len(t) <= 3 and t.startswith("-O")]
    # The last occurrence wins in GCC.
    rows.append("\t".join([os.path.relpath(path), march[-1][7:] if march else "", opt[-1] if opt else ""]))
    full.append(os.path.relpath(path) + ": " + " ".join(toks))
with open(out_tsv, "w") as f:
    f.write("\n".join(sorted(rows)) + "\n" if rows else "")
with open(out_full, "w") as f:
    f.write("\n".join(sorted(full)) + "\n" if full else "")
PY
section "effective -march and -O per source (file, march, opt)"
cat "$TMP/flags.tsv" >> "$TXT"
section "expanded compile flags"
cat "$TMP/flags.full" >> "$TXT"
[ "$(wc -l < "$TMP/flags.tsv" | tr -d ' ')" = 2 ] || fail "expected compile commands for main/main.c and main/nc_targets.c"
while IFS=$'\t' read -r file march opt; do
  [ "$march" = "$EXPECTED_MARCH" ] || fail "$file: -march is '$march', expected $EXPECTED_MARCH"
  [ "$opt" = "$EXPECTED_OPT" ] || fail "$file: optimization flag is '$opt', expected $EXPECTED_OPT"
done < "$TMP/flags.tsv"

section "readelf -A (ISA attributes of the whole ELF, informational)"
"${PFX}readelf" -A "$ELF" >> "$TXT"

section "readelf -W -h -S -s"
"${PFX}readelf" -W -h -S -s "$ELF" > "$TMP/readelf.txt"
cat "$TMP/readelf.txt" >> "$TXT"

# 3. symbols and sections
"${PFX}nm" "$ELF" > "$TMP/nm.txt"
grep -q '[[:space:]]\.iram0\.text[[:space:]]' "$TMP/readelf.txt" || fail "ELF has no .iram0.text section"
grep -q '[[:space:]]\.flash\.text[[:space:]]' "$TMP/readelf.txt" || fail "ELF has no .flash.text section"
section "nc_* symbols (nm)"
for f in $FUNCS; do
  line=$(awk -v s="$f" '$3 == s { print }' "$TMP/nm.txt")
  [ -n "$line" ] || fail "symbol $f not found"
  echo "$line" >> "$TXT"
  addr=${line%% *}
  case "$addr" in
    "$(region_of "$f")"*) ;;
    *) fail "$f is at 0x$addr, expected an address starting with 0x$(region_of "$f")" ;;
  esac
done

# 4. instruction allowlist
printf '%s\n' $ALLOWED > "$TMP/allowed"
for f in $FUNCS; do
  "${PFX}objdump" -M no-aliases --disassemble="$f" "$ELF" > "$TMP/$f.dis"
  section "objdump -M no-aliases --disassemble=$f"
  cat "$TMP/$f.dis" >> "$TXT"
  # Instruction lines look like "42000a5a:<TAB>1141<spaces><TAB>addi<TAB>sp,sp,-16".
  awk -F'\t' '$1 ~ /^[[:space:]]*[0-9a-f]+:$/ { sub(/^[[:space:]]+/, "", $3); split($3, a, /[[:space:]]+/); if (a[1] != "") print a[1] }' "$TMP/$f.dis" > "$TMP/$f.mn"
  count=$(wc -l < "$TMP/$f.mn" | tr -d ' ')
  [ "$count" -gt 0 ] || fail "no instructions parsed from the disassembly of $f"
  bad=$(awk 'NR == FNR { ok[$1] = 1; next } !($1 in ok) { print $1 }' "$TMP/allowed" "$TMP/$f.mn" | sort | uniq -c)
  [ -z "$bad" ] || fail "$f contains instructions outside RV32IMC:
$bad"
  echo "$f: $count instructions, all in RV32IMC" >> "$TMP/gate.txt"
done

section "gate"
{
  echo "-march: $EXPECTED_MARCH (exact), optimization: $EXPECTED_OPT, Zcmp: off"
  cat "$TMP/gate.txt"
  echo "PASS"
} >> "$TXT"
echo "make-fixture: wrote $ELF and $TXT"
