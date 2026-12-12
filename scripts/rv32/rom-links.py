#!/usr/bin/env python3
"""Count and inspect direct save/restore transfers in an RV32 ROM ELF."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import struct
import subprocess


ROOT = Path(__file__).resolve().parents[2]
ROM = ROOT / "tests/rv32/fixtures/esp32c61_rev100_rom.elf"
DUMP = ROOT / "target/release/examples" / ("rv32_dump.exe" if os.name == "nt" else "rv32_dump")
HELPERS = ("__riscv_save_", "__riscv_restore_")


@dataclass(frozen=True)
class Insn:
    pc: int
    length: int
    kind: str
    op: str
    rd: str
    rs1: str
    rs2: str
    imm: int

    @property
    def target(self):
        return (self.pc + self.imm) & 0xFFFFFFFF

    @property
    def edge_kind(self):
        return f"jal x{self.rd}" if self.kind == "jal" else self.op


def read_dump(dump):
    functions = defaultdict(set)
    insns = {}
    owners = defaultdict(set)
    stubs = {}
    for line in dump.splitlines():
        tag, *fields = line.split("\t")
        if tag == "F":
            name, addr, size, _status = fields
            functions[int(addr, 16)].add((name, int(size)))
        elif tag == "S":
            stub, addr, target = fields
            stubs[int(addr, 16)] = (stub, int(target, 16))
        elif tag == "I":
            addr, length, kind, op, rd, rs1, rs2, imm = fields
            pc = int(addr, 16)
            insn = Insn(pc, int(length), kind, op, rd, rs1, rs2, int(imm))
            if insns.setdefault(pc, insn) != insn:
                raise ValueError(f"inconsistent rv32_dump instruction at {pc:#010x}")
            owners[pc].add(name)
    return functions, insns, owners, stubs


def executable_sections(elf):
    # ELF32 LE section headers. Match rv32_dump's SHT_PROGBITS and SHF_ALLOC|SHF_EXECINSTR filter.
    if elf[:7] != b"\x7fELF\x01\x01\x01" or struct.unpack_from("<H", elf, 18)[0] != 243:
        raise ValueError("expected a little-endian RISC-V ELF32")
    offset, = struct.unpack_from("<I", elf, 32)
    entsize, count = struct.unpack_from("<HH", elf, 46)
    if entsize != 40 or count == 0 or offset + entsize * count > len(elf):
        raise ValueError("expected an ELF32 section table")
    sections = []
    for index in range(count):
        _, kind, flags, addr, start, size = struct.unpack_from("<6I", elf, offset + entsize * index)
        if kind == 1 and flags & 6 == 6:
            if start + size > len(elf):
                raise ValueError(f"truncated executable section at {addr:#010x}")
            sections.append((addr, elf[start:start + size]))
    return sections


def check_raw_jal_t0(sections, insns, sites):
    # The low 12 bits encode rd=x5 and opcode=JAL. An upper parcel can match by chance.
    raw_sites = {
        base + offset
        for base, code in sections
        for offset in range(-base % 2, len(code) - 3, 2)
        if struct.unpack_from("<H", code, offset)[0] & 0xFFF == 0x2EF
    }
    if sites - raw_sites:
        raise ValueError("rv32_dump jal x5 site missing from ELF executable bytes")
    upper_parcels = {pc + 2 for pc, insn in insns.items() if insn.length == 4}
    print(f"Raw jal x5 patterns: {len(raw_sites)}")
    for pc in sorted(raw_sites - sites):
        if pc not in insns and pc in upper_parcels:
            label = "upper parcel of decoded 32-bit instruction"
        else:
            label = "unclassified pattern"
        print(f"  {pc:#010x}  {label}")


def show_code(insns, sections, starts, names):
    print("PC          bytes        op     rd rs1 rs2 imm  target")
    for insn in insns:
        if insn.pc in starts:
            print(f"  {names(insn.pc)}")
        raw = next(
            code[insn.pc - base:insn.pc - base + insn.length]
            for base, code in sections
            if base <= insn.pc and insn.pc + insn.length <= base + len(code)
        )
        target = ""
        if insn.kind in ("jal", "br"):
            target = f"  {insn.target:#010x} {names(insn.target)}"
        print(f"{insn.pc:#010x}  {raw.hex(' '):11}  {insn.op:5} "
              f"{insn.rd:>3} {insn.rs1:>3} {insn.rs2:>3} {insn.imm:>6}{target}")


def report(elf, dump, show_edges):
    functions, insns, owners, stubs = read_dump(dump)
    sections = executable_sections(elf)
    helpers = {
        addr: {name for name, _ in symbols if name.startswith(HELPERS)}
        for addr, symbols in functions.items()
        if any(name.startswith(HELPERS) for name, _ in symbols)
    }
    helper_names = set().union(*helpers.values())

    def names(addr):
        labels = {name for name, _ in functions.get(addr, ())}
        if addr in stubs:
            labels.add(stubs[addr][0])
        return ", ".join(sorted(labels))

    edges = [
        insn for _, insn in sorted(insns.items())
        if insn.kind in ("jal", "br")
        and (insn.kind == "jal" and insn.rd == "5" or insn.target in helpers)
    ]
    jal_t0 = {insn.pc for insn in edges if insn.kind == "jal" and insn.rd == "5"}
    print(f"ROM SHA-256: {hashlib.sha256(elf).hexdigest()}")
    print(f"jal x5 sites: {len(jal_t0)}, targets: {len({insns[pc].target for pc in jal_t0})}")
    check_raw_jal_t0(sections, insns, jal_t0)
    print("\nDirect edges (unique source PCs)")
    counts = Counter((insn.target, insn.edge_kind) for insn in edges)
    stub_edges = [(pc, target) for pc, (_, target) in sorted(stubs.items()) if target in helpers]
    counts.update((target, "stub jal x0") for _, target in stub_edges)
    for (target, kind), count in sorted(counts.items()):
        print(f"  {target:#010x}  {kind:12} {count:4}  {names(target) or '(no entry symbol)'}")

    if show_edges:
        print("\nSites (PC, instruction, target, source symbols)")
        for insn in edges:
            print(f"  {insn.pc:#010x}  {insn.edge_kind:12} {insn.target:#010x}  "
                  f"{', '.join(sorted(owners[insn.pc]))}")
        for pc, target in stub_edges:
            print(f"  {pc:#010x}  {'stub jal x0':12} {target:#010x}  {names(pc)}")

    print("\nHelper symbol ranges (end exclusive)")
    for addr in sorted(helpers):
        by_end = defaultdict(list)
        for name, size in sorted(functions[addr]):
            by_end[addr + size].append(name)
        for end, labels in sorted(by_end.items()):
            print(f"  {addr:#010x}..{end:#010x}  {', '.join(labels)}")
    print("\nHelper code (each PC once)")
    show_code((insns[pc] for pc in sorted(insns) if owners[pc] & helper_names),
              sections, helpers, names)

    print("\nuart_tx_one_char")
    for pc, (stub, target) in sorted(stubs.items()):
        if stub == "__call_uart_tx_one_char":
            print(f"  {pc:#010x} {stub} -> {target:#010x}")
    uart = [insns[pc] for pc in sorted(insns) if "uart_tx_one_char" in owners[pc]]
    show_code(uart, sections, functions, names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", nargs="?", type=Path, default=ROM, help="RV32 ROM ELF")
    parser.add_argument("--rv32-dump", type=Path, default=DUMP, help="built rv32_dump executable")
    parser.add_argument("--edges", action="store_true", help="list each matching direct transfer")
    args = parser.parse_args()
    try:
        elf = args.elf.read_bytes()
        dump = subprocess.check_output(
            [args.rv32_dump.resolve(), args.elf.resolve()], encoding="utf-8"
        )
        report(elf, dump, args.edges)
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"rom-links: {exc}\n")


if __name__ == "__main__":
    main()
