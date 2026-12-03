#!/usr/bin/env python3
"""Compare lean/NoCompiler/RV32's decoders with llvm-mc.

  1. every 16-bit parcel (low bits not 11): decodeC against llvm-mc's disassembly;
  2. the same parcels: the expansion, assembled by llvm-mc with C on, must give a
     parcel that expands the same way (the original one, or an equivalent);
  3. a seeded sample of 32-bit words: decode against llvm-mc with C off.

Run from anywhere after `lake build NoCompiler`. LLVM_MC and LAKE override the tools.

The differences are the point of the script, so every group prints its count, a tally by
(Lean, llvm-mc) mnemonic pair and the first examples, and the llvm-mc version is printed up
front: a run on another LLVM than the one the exceptions below were chosen under (LLVM 23)
shows where they differ without a second run. The exceptions are the instructions llvm-mc
knows and the profile excludes (C.EBREAK, the all-zero parcel c.unimp, the base opcodes outside
RV32IM), the Zicbop prefetch hints, and the one equivalence in `same_effect`. Nothing else is
ignored.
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

def main():
    os.chdir(ROOT / "lean")
    bad = False
    v = subprocess.run([MC, "--version"], capture_output=True, text=True)
    print(f"llvm-mc: {MC}: {' | '.join(l.strip() for l in v.stdout.splitlines()[:2])}")

    parcels = [h for h in range(1 << 16) if h & 3 != 3]
    mine = lean("c", parcels)
    theirs = disassemble(parcels, 2, "+m,+c")
    diffs, expansions = [], []
    for h, a in zip(parcels, mine):
        want = theirs.get(h)
        # C.EBREAK and the all-zero parcel (c.unimp) are known to llvm and outside the profile
        if want in ("c.ebreak", "c.unimp"):
            want = None
        got = None if a == "-" else a.split("|")[0]
        if got != want:
            diffs.append((f"{h:#06x}: lean {got!r}, llvm {want!r}", got, want))
        if a != "-" and "|" in a:
            expansions.append((h, a.split("|")[1]))
    bad |= report("compressed decode", diffs, len(parcels))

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
    words = sorted(words)
    mine = lean("w", words)
    theirs = disassemble(words, 4, "+m")
    diffs, prefetches = [], 0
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
            diffs.append((f"{w:#010x}: lean {got!r}, llvm {want!r}", got, want))
    bad |= report("32-bit decode", diffs, len(words))
    print(f"    in the profile: {sum(a != '-' for a in mine)}; prefetch hints read as ORI x0: {prefetches}")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
