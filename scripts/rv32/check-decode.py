#!/usr/bin/env python3
"""Compare lean/NoCompiler/RV32's decoders with llvm-mc.

  1. every 16-bit parcel (low bits not 11): decodeC against llvm-mc's disassembly;
  2. the same parcels: the expansion, assembled by llvm-mc with C on, must give a
     parcel that expands the same way (the original one, or an equivalent);
  3. a seeded sample of 32-bit words: decode against llvm-mc with C off (the SYSTEM words
     among them are left to group 4, which covers every one of their forms);
  4. (unit U19a) the SYSTEM opcode: every funct3, every one of the 4096 CSR numbers and five
     (rd, rs1) pairs. Where funct3 is 1-3 or 5-7 (the Zicsr instructions) Lean is compared with
     llvm-mc with Zicsr on; where it is 0 or 4 (ECALL, EBREAK, MRET, WFI, Zimop, ...) Lean must
     answer none, whatever llvm-mc says. llvm-mc prints a CSR it knows by name and the others as
     numbers, and the names differ between LLVM versions, so each name is turned back into its
     number by assembling `csrrs x0, NAME, x0` with the same llvm-mc and reading the encoding: the
     comparison does not depend on the version's table. A name that does not assemble back is a
     difference.

Run from anywhere after `lake build NoCompiler`. LLVM_MC and LAKE override the tools.

The differences are the point of the script, so every group prints its count, a tally by
(Lean, llvm-mc) mnemonic pair and the first examples, and the llvm-mc version is printed up
front: a run on another LLVM than the one the exceptions below were chosen under (LLVM 23)
shows where they differ without a second run. The exceptions are the instructions llvm-mc
knows and the profile excludes (C.EBREAK, the all-zero parcel c.unimp, the base opcodes outside
RV32IM and Zicsr, the SYSTEM forms with funct3 0 or 4), the Zicbop prefetch hints, the one
equivalence in `same_effect`, and `unimp`, llvm-mc's name for csrrw x0, cycle, x0. Nothing else
is ignored.
"""
import collections, os, random, re, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MC = (os.environ.get("LLVM_MC")
      or next((p for n in ("llvm-mc", "llvm-mc-20", "llvm-mc-19", "llvm-mc-18") if (p := shutil.which(n))), None)
      or "/opt/homebrew/opt/llvm/bin/llvm-mc")
LAKE = os.environ.get("LAKE", "lake")
BASE = ("lui auipc jal jalr beq bne blt bge bltu bgeu lb lh lw lbu lhu sb sh sw addi slti sltiu "
        "xori ori andi slli srli srai add sub sll slt sltu xor srl sra or and mul mulh mulhsu "
        "mulhu div divu rem remu").split()

def run(args, text):
    r = subprocess.run(args, input=text, capture_output=True, text=True)
    if r.returncode and "llvm-mc" not in args[0]:
        sys.exit(r.stderr[-2000:])
    return r

def norm(t):
    return " ".join(t.split())

def encoding(line):
    m = re.search(r"# encoding: \[([^\]]*)\]", line)
    if not m:
        return None, None
    bs = bytes(int(b, 16) for b in m.group(1).split(","))
    return int.from_bytes(bs, "little"), norm(line.split("#")[0])

def canonical(want):
    """Spelling only. llvm-mc (up to at least 20) names the shift-by-zero HINTs c.slli64,
    c.srli64 and c.srai64 and prints them with one operand; the Lean decoder, and llvm-mc 23,
    print `c.slli rd, 0` (zca.adoc, norm:c-slli_hint, norm:c-srli_hint: shamt=0 is a HINT; the
    mnemonic is the same instruction)."""
    return re.sub(r"^(c\.(?:slli|srli|srai))64 (x\d+)$", r"\1 \2, 0", want) if want else want

# Encodings the spec reserves, which an older llvm-mc nevertheless decodes. Each entry is
# (name, first llvm major that rejects or prints it as Lean does, citation, matcher). The matcher
# gets the parcel or word, Lean's answer and llvm-mc's answer, and says yes only when the
# encoding is in the class AND llvm-mc's text is exactly what the old decoder is known to print.
# The old behaviour was read from the LLVM sources at the release tags
# (llvm/lib/Target/RISCV/{Disassembler/RISCVDisassembler.cpp,RISCVInstrInfo.td,RISCVInstrInfoC.td}):
#   llvmorg-18.1.3 and llvmorg-19.1.0: `uimmlog2xlen` and `uimmlog2xlennonzero` decode with
#     decodeUImmOperand<6> / decodeUImmNonZeroOperand<6> and a "TODO: should ensure invalid shamt is
#     rejected when decoding"; llvmorg-20.1.0 decodes them with decodeUImmLog2XLen(NonZero)Operand,
#     which fails for shamt >= 32 without Feature64Bit.
#   llvmorg-18.1.3 .. 20.1.0: decodeCLUIImmOperand has no zero check, and C_LUI_HINT decodes its
#     immediate with decodeRVCInstrRdSImm (signed); llvmorg-21.1.0 rejects zero in
#     decodeCLUIImmOperand and decodes the hint with decodeRVCInstrRdCLUIImm.
# Which release a given Lean-vs-llvm difference needs is not guessed: a parcel or word counts only if
# its text is the one the old source produces.
def _c_shift_text(h):
    sh = 32 + ((h >> 2) & 31)
    if h & 3 == 2 and h >> 13 == 0:
        return "c.slli x%d, %d" % ((h >> 7) & 31, sh)
    if h & 3 == 1 and h >> 13 == 4 and (h >> 10) & 3 in (0, 1):
        return "c.%s x%d, %d" % (("srli", "srai")[(h >> 10) & 3], 8 + ((h >> 7) & 7), sh)
    return None

def _c_lui_fields(h):
    if h & 3 == 1 and h >> 13 == 3:
        return (h >> 7) & 31, ((h >> 12) & 1) << 5 | (h >> 2) & 31
    return None

def _c_lui_zero(h, got, want):
    f = _c_lui_fields(h)
    return bool(f and f[1] == 0 and f[0] != 2 and got is None and want == f"c.lui x{f[0]}, 0")

def _c_lui_hint_negative(h, got, want):
    f = _c_lui_fields(h)
    return bool(f and f[0] == 0 and f[1] >= 32
                and want == f"c.lui x0, {f[1] - 64}" and got == f"c.lui x0, {(1 << 20) + f[1] - 64}")

def _w_shift(w, got, want):
    f3, f6 = (w >> 12) & 7, w >> 26
    m = {(1, 0): "slli", (5, 0): "srli", (5, 16): "srai"}.get((f3, f6))
    return bool(m and w & 0x7f == 0x13 and (w >> 25) & 1 and got is None
                and want == f"{m} x{(w >> 7) & 31}, x{(w >> 15) & 31}, {(w >> 20) & 63}")

SHIFT20 = ("RV32 shift with shamt[5]=1: RV32I leaves imm[11:5] at 0000000/0100000 "
           "(rv32.adoc int-comp-slli-srli-srai: imm[11:5] = 0, 0, 32), so bit 25 set is no "
           "RV32I shift and decoding it is UNSPECIFIED (rv32.adoc:124); the C forms say "
           "shamt[5] must be zero, shamt[5]=1 is designated for custom extensions "
           "(zca.adoc norm:c-slli_shamt5, norm:c-srli_shamt5). Lean rejects it. llvm-mc < 20")
LEGACY = {
    "compressed": [
        ("c.slli/c.srli/c.srai shamt[5]=1", 20, SHIFT20,
         lambda h, got, want: got is None and want is not None and want == _c_shift_text(h)),
        ("c.lui nzimm=0, rd != x2 (rd=x0 included)", 21,
         "c.lui with imm=0 is reserved, rd=x2 is c.addi16sp (zca.adoc norm:c-lui_rsv). Lean "
         "rejects it. llvm-mc < 21", _c_lui_zero),
        ("c.lui x0, imm<0 HINT printed signed", 21,
         "c.lui with rd=x0 and imm!=0 is a HINT (zca.adoc norm:c-lui_hint), which Lean "
         "decodes; llvm-mc < 21 prints a negative immediate as -N where Lean and newer llvm-mc "
         "print the 20-bit value 1048576-N, the same lui operand", _c_lui_hint_negative),
    ],
    "32-bit": [
        ("slli/srli/srai shamt[5]=1", 20, SHIFT20, _w_shift),
    ],
}

def legacy_class(table, x, got, want, major):
    """The name of the LEGACY class that excuses this difference, or None."""
    for name, fixed, _, match in table:
        if major is not None and major < fixed and match(x, got, want):
            return name
    return None

def llvm_major(version_text):
    m = re.search(r"LLVM version (\d+)", version_text)
    return int(m.group(1)) if m else None

def same_effect(e):
    """`addi r, r, 0` (the C.ADDI hint) and `add r, x0, r` (C.MV r, r) both leave r alone;
    llvm-mc assembles the former to the latter."""
    return re.sub(r"^addi (x\d+), \1, 0$", r"add \1, x0, \1", e)

def disassemble(words, size, mattr):
    text = "".join(" ".join(f"0x{b:02x}" for b in w.to_bytes(size, "little")) + "\n" for w in words)
    r = run([MC, "--disassemble", "-triple=riscv32", f"-mattr={mattr}", "-M", "no-aliases",
             "-M", "numeric", "-show-encoding"], text)
    out = {}
    for line in r.stdout.splitlines():
        w, t = encoding(line)
        if w is not None and len(line.split("encoding: [")[1].split(",")) == size:
            out[w] = t
    return out

def lean(kind, words):
    r = run([LAKE, "env", "lean", "--run", str(ROOT / "scripts/rv32/Dump.lean")],
            "".join(f"{kind} {w}\n" for w in words))
    lines = r.stdout.splitlines()
    if len(lines) != len(words):
        sys.exit(f"lean answered {len(lines)} of {len(words)}\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return lines

def kind(text):
    """The mnemonic of an `a b c` answer, or the answer itself when it is not one."""
    return "none" if text is None else text.split()[0]

def report(name, diffs, n):
    """`diffs` are (line, lean answer, llvm-mc answer) or plain strings."""
    print(f"{name}: {n} checked, {len(diffs)} differ")
    pairs = collections.Counter(
        (kind(d[1]), kind(d[2])) for d in diffs if isinstance(d, tuple))
    for (a, b), k in pairs.most_common(15):
        print(f"    {k:6d} x lean {a}, llvm-mc {b}")
    for d in diffs[:25]:
        print("   ", d[0] if isinstance(d, tuple) else d)
    return bool(diffs)

def accepted_report(name, counts, major):
    """Print how many differences each LEGACY class excused, so a reviewer sees them."""
    print(f"{name}: accepted as known older-llvm-mc behaviour (llvm-mc major {major}):")
    for cname, fixed, _, _ in LEGACY[name]:
        print(f"    {counts.get(cname, 0):6d} x {cname} (llvm-mc < {fixed})")

# The 18 words CI's 32-bit sample (seed 61) got differently from Ubuntu's llvm-mc 18.1.3, as logged.
CI18_WORDS = {
    0x02a45693: "srli x13, x8, 42", 0x02c3d493: "srli x9, x7, 44", 0x02ce5293: "srli x5, x28, 44",
    0x02d3d093: "srli x1, x7, 45", 0x030a1c93: "slli x25, x20, 48", 0x03331693: "slli x13, x6, 51",
    0x03395393: "srli x7, x18, 51", 0x03e19c13: "slli x24, x3, 62", 0x03f9dc13: "srli x24, x19, 63",
    0x4236d813: "srai x16, x13, 35", 0x425b5393: "srai x7, x22, 37", 0x42e7d313: "srai x6, x15, 46",
    0x4318d693: "srai x13, x17, 49", 0x4319dd93: "srai x27, x19, 49", 0x4322db13: "srai x22, x5, 50",
    0x43a1d393: "srai x7, x3, 58", 0x43c55393: "srai x7, x10, 60", 0x43d85993: "srai x19, x16, 61",
}

def self_test():
    """The LEGACY classes against a model of llvm-mc 18's answers, made from the encodings.
    Needs no llvm-mc and no Lean. The counts must be the ones CI logged for LLVM 18.1.3:
    compressed 1024 c.slli, 256 c.srli, 256 c.srai, 32 c.slli64, 32 c.lui text, 31 c.lui
    zero, 8 c.srli64, 8 c.srai64; 32-bit 9 srai, 6 srli, 3 slli."""
    table, n = LEGACY["compressed"], collections.Counter()
    for h in range(1 << 16):
        if h & 3 == 3:
            continue
        shift, f = _c_shift_text(h), _c_lui_fields(h)
        got = want = None
        if shift and (h >> 12) & 1:
            want = shift                                    # reserved, old llvm-mc decodes it
        elif f and f[1] == 0 and f[0] != 2:
            want = f"c.lui x{f[0]}, 0"                      # reserved, old llvm-mc decodes it
        elif f and f[0] == 0 and f[1] >= 32:                # a HINT both decode, spelt differently
            got, want = f"c.lui x0, {(1 << 20) + f[1] - 64}", f"c.lui x0, {f[1] - 64}"
        else:
            continue
        cls = legacy_class(table, h, got, want, 18)
        assert cls, f"{h:#06x} {got!r} {want!r} is in no class"
        assert legacy_class(table, h, got, want, 23) is None
        n[(cls, kind(want))] += 1
        # a decoder that answers differently than the old llvm-mc does is not excused
        assert legacy_class(table, h, got, want + "0", 18) is None
    for (cls, m), k in sorted(n.items()):
        print(f"    {k:6d} x {cls} ({m})")
    by = collections.Counter(c for (c, _), k in n.items() for _ in range(k))
    assert by["c.slli/c.srli/c.srai shamt[5]=1"] == 1536, by
    assert by["c.lui nzimm=0, rd != x2 (rd=x0 included)"] == 31, by
    assert by["c.lui x0, imm<0 HINT printed signed"] == 32, by
    # llvm-mc 20 has the shift fix and not the c.lui fix; 21 has both
    assert legacy_class(table, 0x1002, None, "c.slli x0, 32", 20) is None
    assert legacy_class(table, 0x6001, None, "c.lui x0, 0", 20) == table[1][0]
    assert legacy_class(table, 0x6001, None, "c.lui x0, 0", 21) is None
    assert legacy_class(table, 0x6101, None, "c.lui x2, 0", 18) is None      # rd=x2 is c.addi16sp
    assert legacy_class(table, 0x1002, None, None, 18) is None
    assert canonical("c.slli64 x5") == "c.slli x5, 0" and canonical("c.srai64 x9") == "c.srai x9, 0"
    assert canonical("c.slli x5, 3") == "c.slli x5, 3" and canonical(None) is None
    for w, text in CI18_WORDS.items():
        assert legacy_class(LEGACY["32-bit"], w, None, text, 18) == "slli/srli/srai shamt[5]=1", hex(w)
        assert legacy_class(LEGACY["32-bit"], w, None, text, 20) is None
        assert legacy_class(LEGACY["32-bit"], w, "other", text, 18) is None
    m = collections.Counter(t.split()[0] for t in CI18_WORDS.values())
    assert m == {"srai": 9, "srli": 6, "slli": 3}, m
    # the C shift classes: 1024 c.slli, 256 + 256 c.srli/c.srai, as in CI
    assert (n[("c.slli/c.srli/c.srai shamt[5]=1", "c.slli")], n[("c.slli/c.srli/c.srai shamt[5]=1", "c.srli")],
            n[("c.slli/c.srli/c.srai shamt[5]=1", "c.srai")]) == (1024, 256, 256)
    print("self-test ok")

SYSTEM_PAIRS = [(0, 0), (0, 5), (5, 0), (5, 5), (15, 31)]
CSR_OPS = {"csrrw", "csrrs", "csrrc", "csrrwi", "csrrsi", "csrrci"}
UNIMP = 0xc0001073   # csrrw x0, cycle, x0: the canonical unimp, which llvm-mc names so

def csr_numbers(names):
    """The number of each CSR name, by assembling `csrrs x0, NAME, x0` with llvm-mc (Zicsr on)
    and reading bits 31..20 of the encoding. A name that does not assemble is left out."""
    out = {}
    def assemble(batch):
        r = run([MC, "-triple=riscv32", "-mattr=+m,+zicsr", "-M", "no-aliases", "-M", "numeric",
                 "-show-encoding"], "".join(f"csrrs x0, {n}, x0\n" for n in batch))
        got = []
        for line in r.stdout.splitlines():
            w, text = encoding(line)
            if w is not None:
                got.append((text.split(",")[1].strip(), w >> 20))
        return got
    for printed, num in assemble(sorted(names)):
        out[printed] = num
    # a name the printer spells differently from the parser's canonical name: one at a time
    for n in sorted(set(names) - set(out)):
        got = assemble([n])
        if len(got) == 1:
            out[n] = got[0][1]
    return out

def csr_text(want, numbers):
    """llvm-mc's `csrrX rd, CSR, src` with the CSR as a decimal number, or None when the name
    has no number."""
    m = re.match(r"^(csrr[wsc]i?) (x\d+), ([^,]+), (\S+)$", want)
    if not m:
        return want
    op, rd, c, src = m.groups()
    if re.fullmatch(r"\d+", c):
        num = int(c)
    elif re.fullmatch(r"0x[0-9a-fA-F]+", c):
        num = int(c, 16)
    elif c in numbers:
        num = numbers[c]
    else:
        return None
    return f"{op} {rd}, {num}, {src}"

def system_group():
    """Group 4. Returns True when there is a difference."""
    words = sorted({(c << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | 0x73
                    for f3 in range(8) for c in range(4096) for rd, rs1 in SYSTEM_PAIRS})
    mine = lean("w", words)
    theirs = disassemble(words, 4, "+m,+zicsr")
    names = set()
    for w in words:
        want = theirs.get(w)
        m = want and re.match(r"^csrr[wsc]i? x\d+, ([^,]+), \S+$", want)
        if m and not re.fullmatch(r"\d+|0x[0-9a-fA-F]+", m.group(1)):
            names.add(m.group(1))
    numbers = csr_numbers(names)
    unnamed = sorted(names - set(numbers))
    diffs, compared, nones, unimp, other = [], 0, 0, 0, collections.Counter()
    for w, a in zip(words, mine):
        f3 = (w >> 12) & 7
        got = None if a == "-" else a
        if f3 in (0, 4):
            # outside the profile: Lean must have no instruction, whatever llvm-mc decodes
            nones += 1
            other[kind(theirs.get(w))] += 1
            if got is not None:
                diffs.append((f"{w:#010x}: lean {got!r}, funct3 {f3} is outside the profile", got, None))
            continue
        want = theirs.get(w)
        if w == UNIMP and want == "unimp":
            unimp += 1
            want = "csrrw x0, cycle, x0"
        if want is not None and want.split()[0] not in CSR_OPS:
            diffs.append((f"{w:#010x}: lean {got!r}, llvm {want!r} (not a Zicsr instruction)", got, want))
            continue
        norm_want = csr_text(want, numbers) if want is not None else None
        if want is not None and norm_want is None:
            diffs.append((f"{w:#010x}: lean {got!r}, llvm {want!r} (the name does not assemble back)", got, want))
            continue
        compared += 1
        if got != norm_want:
            diffs.append((f"{w:#010x}: lean {got!r}, llvm {norm_want!r}", got, norm_want))
    bad = report("SYSTEM decode", diffs, len(words))
    print(f"    Zicsr forms compared with llvm-mc: {compared}; CSR names llvm-mc printed: {len(names)}, "
          f"turned back into numbers: {len(numbers)}" + (f", not: {unnamed[:10]}" if unnamed else ""))
    print(f"    funct3 0 or 4, none in Lean: {nones} (llvm-mc's answers: "
          f"{', '.join(f'{k} {n}' for k, n in other.most_common(8))})")
    print(f"    `unimp` read as csrrw x0, cycle, x0: {unimp}")
    return bad or bool(unnamed)

def main():
    if "--self-test" in sys.argv:
        return self_test()
    os.chdir(ROOT / "lean")
    bad = False
    v = subprocess.run([MC, "--version"], capture_output=True, text=True)
    version_text = v.stdout
    major = llvm_major(version_text)
    print(f"llvm-mc: {MC}: {' | '.join(l.strip() for l in v.stdout.splitlines()[:2])}")
    if major is None:
        print("llvm-mc major version not recognised: no older-llvm-mc class is accepted")

    parcels = [h for h in range(1 << 16) if h & 3 != 3]
    mine = lean("c", parcels)
    theirs = disassemble(parcels, 2, "+m,+c")
    diffs, expansions = [], []
    accepted, renamed = collections.Counter(), 0
    for h, a in zip(parcels, mine):
        want = theirs.get(h)
        # C.EBREAK and the all-zero parcel (c.unimp) are known to llvm and outside the profile
        if want in ("c.ebreak", "c.unimp"):
            want = None
        if canonical(want) != want:
            renamed += 1
            want = canonical(want)
        got = None if a == "-" else a.split("|")[0]
        if got != want:
            cls = legacy_class(LEGACY["compressed"], h, got, want, major)
            if cls:
                accepted[cls] += 1
            else:
                diffs.append((f"{h:#06x}: lean {got!r}, llvm {want!r}", got, want))
        if a != "-" and "|" in a:
            expansions.append((h, a.split("|")[1]))
    bad |= report("compressed decode", diffs, len(parcels))
    print(f"    spelling normalised (c.slli64/c.srli64/c.srai64 = shamt 0): {renamed}")
    accepted_report("compressed", accepted, major)

    # llvm-mc compresses a base instruction when it can; where it does, the parcel must
    # expand to that same base instruction.
    text = "".join(e + "\n" for _, e in expansions)
    r = run([MC, "-triple=riscv32", "-mattr=+m,+c", "-M", "no-aliases", "-M", "numeric",
             "-show-encoding"], text)
    encs = []
    for line in r.stdout.splitlines():
        m = re.search(r"# encoding: \[([^\]]*)\]", line)
        if m:
            bs = bytes(int(b, 16) for b in m.group(1).split(","))
            encs.append(bs)
    if len(encs) != len(expansions):
        sys.exit(f"llvm-mc assembled {len(encs)} of {len(expansions)}\n{r.stderr[:2000]}")
    expands = {h: e for h, e in expansions}
    diffs, uncompressed = [], []
    for (h, e), bs in zip(expansions, encs):
        if len(bs) != 2:
            uncompressed.append((h, e))
            continue
        back = int.from_bytes(bs, "little")
        if same_effect(expands.get(back) or "") != same_effect(e):
            diffs.append(f"{h:#06x}: {e!r} assembles to {back:#06x}, which expands to {expands.get(back)!r}")
    bad |= report("expansion round trip", diffs, len(expansions) - len(uncompressed))
    kinds = sorted({e.split()[0] for _, e in uncompressed})
    print(f"    not compressed by llvm-mc (hints and the like): {len(uncompressed)} {kinds}")

    rng = random.Random(61)
    opcodes = [0x37, 0x17, 0x6f, 0x67, 0x63, 0x03, 0x23, 0x13, 0x33]
    words = set()
    for opc in opcodes:
        for f3 in range(8):
            for f7 in range(128):
                for _ in range(2):
                    words.add((f7 << 25) | (rng.getrandbits(10) << 15) | (f3 << 12) |
                              (rng.getrandbits(5) << 7) | opc)
    while len(words) < 100_000:
        w = rng.getrandbits(32) | 3
        if (w >> 2) & 7 != 7:
            words.add(w)
    system = {w for w in words if w & 0x7f == 0x73}
    words = sorted(words - system)
    mine = lean("w", words)
    theirs = disassemble(words, 4, "+m")
    diffs, prefetches, accepted = [], 0, collections.Counter()
    for w, a in zip(words, mine):
        want = theirs.get(w)
        if want is not None and want.split()[0] not in BASE:
            want = None
        got = None if a == "-" else a
        # Zicbop's prefetch.i/r/w are HINTs in the ORI x0 space (rs2 field 0, 1, 3); llvm-mc
        # names them even with Zicbop off. As ORI x0 they change no state.
        if want is None and w & 0x7fff == 0x6013 and (w >> 20) & 0x1f in (0, 1, 3):
            prefetches += 1
            continue
        if got != want:
            cls = legacy_class(LEGACY["32-bit"], w, got, want, major)
            if cls:
                accepted[cls] += 1
            else:
                diffs.append((f"{w:#010x}: lean {got!r}, llvm {want!r}", got, want))
    bad |= report("32-bit decode", diffs, len(words))
    accepted_report("32-bit", accepted, major)
    print(f"    in the profile: {sum(a != '-' for a in mine)}; prefetch hints read as ORI x0: {prefetches}")
    print(f"    SYSTEM words of the sample left to the SYSTEM group: {len(system)}")

    bad |= system_group()
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
