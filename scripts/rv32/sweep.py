"""Replay the checked-in RV32 annotation sets. Run with --prove for kernel proofs."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FX = ROOT / "tests/rv32/fixtures"
FIRMWARE = FX / "esp32c61.elf"
ROM = FX / "esp32c61_rev100_rom.elf"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def digest(files):
    h = hashlib.sha256()
    for path in files:
        with path.open("rb") as f:
            for block in iter(lambda: f.read(1024 * 1024), b""):
                h.update(block)
    return h.hexdigest()


def symbol(stem):
    # Variant suffixes are part of the fixture name, not the ELF symbol.
    # Keep dotted ELF names intact (including GCC's .part.0).
    if stem.endswith(".all-fd.tail8"):
        return stem.removesuffix(".all-fd.tail8")
    base, _, suffix = stem.removesuffix(".rom").rpartition(".")
    if suffix in {"variant", "short", "zero", "aligned16", "blocks16", "tail8", "tail12", "wipe", "words",
                  "bytes3", "elf-sha256", "empty", "full", "mspi", "no-yield-hook", "rtos", "device", "queue", "item",
                  "slot", "guard", "flash", "sched", "digit", "slice", "port", "default", "mode", "pin", "hw", "libc", "task", "depth", "tls"}:
        return base
    if stem.endswith(".rom"):
        return "rom:" + stem[:-4]
    return stem.partition(".timg")[0]


def cases():
    sets = {}
    for line in (HERE / "sweep.txt").read_text(encoding="utf8").splitlines():
        root, expected, *deps = line.split()
        if root in sets:
            raise ValueError(f"duplicate case {root}")
        if expected not in {"proved", "proved_may_loop", "proved_may_stop", "proved_assuming"}:
            raise ValueError(f"unknown verdict for {root}: {expected}")
        sets[root] = (expected, deps)
    files = {p.stem for p in FX.glob("*.ann")} - {
        "__udivdi3", "__umoddi3", "nc_sum_contradiction"
    }
    roots = {name.removeprefix("rom:") for name in sets}
    if files != roots:
        raise ValueError(f"fixture/manifest mismatch: {sorted(files ^ roots)}")
    return sets


def image_matches(rows, members, rom_sha):
    """Every result must describe the same set and identify any ROM it uses."""
    uses_rom = any(n.startswith(("rom:", "__call_")) for n in members)
    for row in rows:
        if sorted(row.get("set", [])) != sorted(members):
            return False
        rom = row.get("rom")
        if uses_rom or rom is not None:
            if not rom or rom.get("name") != ROM.name or rom.get("sha256") != rom_sha:
                return False
    return True


def run(opts, sets, root):
    expected, deps = sets[root]
    cmd = [opts.nc, "safe", "prove" if opts.prove else "check", FIRMWARE,
           "--rom", ROM]
    members = {}
    assumptions = []
    for spec in [root, *deps]:
        if spec.startswith("__call_"):
            # The ROM table entry is included automatically with its implementation.
            impl = spec.removeprefix("__call_")
            if impl in assumptions:
                members[spec] = "proved_assuming"
            else:
                members[spec] = members["rom:" + impl if "rom:" + impl in members else impl]
            continue
        stem = spec.removeprefix("?")
        ann = FX / (stem.removeprefix("rom:") + ".ann")
        if spec.startswith("?"):
            assumptions.append(symbol(stem))
            cmd.extend(["--assume", f"{symbol(stem)}={ann}"])
        else:
            members[symbol(stem)] = sets[stem][0]
            cmd.extend(["--function", symbol(stem), "--ann", ann])
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "rows.jsonl"
        if opts.prove:
            cmd.extend(["--mem", opts.mem, "--timeout", str(opts.timeout), "--out", out])
        p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8", errors="replace")
        if p.returncode:
            return "FAIL", p.stdout
        if not opts.prove:
            names = re.findall(r"^(\S+): checked ", p.stdout, re.MULTILINE)
            if sorted(names) != sorted(members):
                return "FAIL", f"expected {sorted(members)}, got {names}"
            return "checked", ""
        rows = [json.loads(s) for s in out.read_text(encoding="utf8").splitlines()]
        results = {r["function"]: r["result"] for r in rows}
        if (len(results) != len(rows) or results != members
                or not image_matches(rows, members, opts.rom_sha)
                or any(r["target"] != "riscv32" or r["axioms"] != AXIOMS
                       or [a["name"] for a in r.get("assumes", [])] != assumptions
                       for r in rows)):
            return "FAIL", f"expected {members}, got {rows}"
        return expected, ""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="*", help="first column of sweep.txt (default all)")
    parser.add_argument("--nc", type=Path, default=ROOT / "target/release/nocompiler")
    parser.add_argument("--prove", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--mem", default="16G", help="per proof")
    parser.add_argument("--timeout", type=int, default=600, help="seconds per proof")
    opts = parser.parse_args()
    opts.nc = opts.nc.resolve()
    if os.name == "nt" and not opts.nc.suffix:
        opts.nc = opts.nc.with_suffix(".exe")
    if opts.jobs < 1:
        parser.error("--jobs must be positive")
    sets = cases()
    roots = opts.roots or list(sets)
    for name in roots:
        if name not in sets:
            parser.error(f"unknown root {name}")
    print("CLI sha256", digest([opts.nc]))
    print("Firmware sha256", digest([FIRMWARE]))
    if opts.prove:
        opts.rom_sha = digest([ROM])
        print("ROM sha256", opts.rom_sha)
        print("Lean source sha256", digest(sorted((ROOT / "lean/NoCompiler").rglob("*.lean"))))
    counts = Counter()
    with ThreadPoolExecutor(opts.jobs) as pool:
        for root, (status, detail) in zip(roots, pool.map(lambda n: run(opts, sets, n), roots)):
            counts[status] += 1
            print(root, status, detail, flush=True)
    print(dict(counts))
    return int(bool(counts["FAIL"]))


if __name__ == "__main__":
    raise SystemExit(main())
