"""Compare a firmware batch with U100 and prove additional sweep roots by address."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import subprocess

import sweep


def index(report, baseline, cli_sha):
    if (report["roots"] != "firmware" or report["mode"] != "check"
            or report.get("cli_sha256") != cli_sha
            or report["firmware_sha256"] != sweep.digest([sweep.FIRMWARE])
            or report["rom_sha256"] != sweep.digest([sweep.ROM])):
        raise ValueError("expected a full firmware check with the same CLI and fixture ROM")
    entries = {}
    names = defaultdict(list)
    for row in report["rows"]:
        entry = int(row["entry"], 16)
        if entry in entries or row["function"].startswith("rom:"):
            raise ValueError(f"duplicate or non-firmware entry {entry:#x}")
        entries[entry] = row
        names[row["function"]].append(entry)
    if len(entries) != 851:
        raise ValueError("expected all 851 firmware entries")
    seen = {}
    for old in baseline:
        entry = int(old["entry"], 16)
        row = entries[entry]
        name = old["function"]
        if (old["result"] not in {"proved", "proved_may_loop", "proved_may_stop"}
                or entry in seen or row["function"] != name or row["result"] != "checked"
                or row["annotations"][name].replace("\r\n", "\n") != json.loads(old["root_contract"])):
            raise ValueError(f"baseline mismatch at {entry:#x} ({name})")
        seen[entry] = old["result"]
    if len(seen) != 401:
        raise ValueError("incomplete U100 baseline")
    return entries, names, seen


def plan(roots, sets, names, seen):
    pending = {}
    for root in roots:
        if root == "prvNotifyQueueSetContainer.sched":
            raise ValueError("zero-sized queue-set items are a reference case only")
        result, deps = sets[root]
        name = sweep.symbol(root)
        candidates = names.get(name, [])
        if not candidates and not name.startswith("rom:"):
            base, sep, address = name.rpartition(".at_0x")
            if sep and len(address) == 8:
                candidates = [a for a in names.get(base, []) if f"{a:08x}" == address]
        if (len(candidates) != 1 or name.startswith("rom:")
                or result not in {"proved", "proved_may_loop", "proved_may_stop"}
                or any(dep.startswith("?") for dep in deps)):
            raise ValueError(f"not a unique firmware root with closed dependencies: {root}")
        entry, = candidates
        if entry in seen or entry in pending:
            raise ValueError(f"already counted: {root} at {entry:#x}")
        pending[entry] = root
    return pending


def include_ledger(sets, names, seen, unit, count, nc):
    """Carry forward the published proofs and exclude aliases of their addresses."""
    with (sweep.ROOT / f"docs/rv32/u{unit}-firmware.tsv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    pending = plan([row["root"] for row in rows], sets, names, seen)
    if len(pending) != count:
        raise ValueError(f"incomplete U{unit} baseline")
    for row in rows:
        root = row["root"]
        entry = int(row["entry"], 16)
        if (pending.pop(entry, None) != root or sweep.symbol(root) != row["function"]
                or sets[root][0] != row["result"]
                or (sweep.FX / (root + ".ann")).read_text(encoding="utf8") != json.loads(row["root_contract"])):
            raise ValueError(f"U{unit} baseline mismatch at {root}")
        # Batch may have selected a different contract. Replay this exact closure
        # with the current checker before carrying forward its historical proof.
        status, detail = sweep.run(argparse.Namespace(nc=nc, prove=False), sets, root)
        if status != "checked":
            raise ValueError(f"U{unit} regression at {root}: {detail}")
        seen[entry] = row["result"]


def verify_address(nc, name, addr):
    # Disasm reports the symbol before decoding. A zero parcel can stop the
    # listing. Only the subsequent full proof can establish unreachability.
    listing = subprocess.run(
        [nc, "safe", "disasm", sweep.FIRMWARE, "--function", name],
        capture_output=True, encoding="utf8")
    if not listing.stdout.startswith(f"{name}: {addr:#010x},"):
        raise ValueError(f"wrong firmware address for {name}")
    if not (listing.returncode == 1 and listing.stdout.rstrip().endswith(
            "  ?  0000      (not in the RV32IMC profile)")):
        listing.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("roots", nargs="*", help="sweep.txt roots to prove beyond U100")
    parser.add_argument("--nc", type=Path, default=sweep.ROOT / "target/release/nocompiler")
    parser.add_argument("--mem", default="24G")
    parser.add_argument("--jobs", type=int, default=1, help="parallel proofs; --mem applies per job")
    ledgers = {106: 10, 113: 19, 116: 11, 118: 5, 123: 7, 125: 1, 126: 4, 127: 2, 128: 4, 129: 5, 131: 1, 132: 1, 133: 1, 134: 1, 135: 2, 136: 1, 137: 2, 138: 2, 139: 1, 141: 2, 142: 1}
    for unit in ledgers:
        parser.add_argument(f"--include-u{unit}", action="store_true",
                            help=f"include all published ledgers through U{unit}")
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--ledger", type=Path, help="write new proofs as TSV; must not exist")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.ledger and not args.roots:
        parser.error("--ledger requires at least one additional root")
    args.nc = args.nc.resolve()
    if os.name == "nt" and not args.nc.suffix:
        args.nc = args.nc.with_suffix(".exe")
    report = json.loads(args.report.read_text(encoding="utf8"))
    cli_sha = sweep.digest([args.nc])
    with (sweep.ROOT / "docs/rv32/u100-firmware.tsv").open(encoding="utf8", newline="") as f:
        entries, names, seen = index(report, csv.DictReader(f, delimiter="\t"), cli_sha)
    through = max((u for u in ledgers if getattr(args, f"include_u{u}")), default=100)
    if args.roots or through > 100:
        sets = sweep.cases()
        for unit, count in ledgers.items():
            if unit <= through:
                include_ledger(sets, names, seen, unit, count, args.nc)
    if args.roots:
        pending = plan(args.roots, sets, names, seen)
        if args.ledger and args.ledger.exists():
            parser.error("ledger already exists")
        print("CLI sha256", cli_sha)
        print("Lean source sha256", sweep.digest(sorted((sweep.ROOT / "lean/NoCompiler").rglob("*.lean"))))
        print("Firmware sha256", report["firmware_sha256"])
        print("ROM sha256", report["rom_sha256"])
        if args.ledger:
            with args.ledger.open("x", encoding="utf8", newline="") as f:
                csv.writer(f, delimiter="\t", lineterminator="\n").writerow(
                    ["entry", "function", "result", "root", "root_contract"])
        args.prove = True
        args.rom_sha = report["rom_sha256"]
        def prove(item):
            addr, root = item
            # Resolve the selector on the actual firmware before attributing a proof
            # to a report row. A ROM fallback or an edited report cannot add an entry.
            name = sweep.symbol(root)
            verify_address(args.nc, name, addr)
            status, detail = sweep.run(args, sets, root)
            return addr, root, name, status, detail

        # A single writer keeps the ledger ordered even when proofs finish out of order.
        failed = []
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for addr, root, name, status, detail in pool.map(prove, sorted(pending.items())):
                if status != sets[root][0]:
                    failed.append(root)
                    print(f"{root}: {detail}", flush=True)
                    continue
                print(f"{addr:#010x}\t{root}\t{status}", flush=True)
                seen[addr] = status
                ann = (sweep.FX / (root + ".ann")).read_text(encoding="utf8")
                if args.ledger:
                    with args.ledger.open("a", encoding="utf8", newline="") as f:
                        csv.writer(f, delimiter="\t", lineterminator="\n").writerow(
                            [f"{addr:#010x}", name, status, root, json.dumps(ann, ensure_ascii=False)])
        if failed:
            raise SystemExit(f"failed proofs: {', '.join(failed)}")
    rest = [r for addr, r in entries.items() if addr not in seen]
    print("Cumulative including U100:", len(seen), dict(Counter(seen.values())))
    print("Remaining by first diagnostic in input report:",
          Counter(r.get("blocker", {}).get("rule", r["result"]) for r in rest).most_common())


if __name__ == "__main__":
    main()
