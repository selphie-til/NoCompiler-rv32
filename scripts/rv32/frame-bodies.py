#!/usr/bin/env python3
"""Check or regenerate the RV32 ROM frame bodies in Rust and Lean."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
ROM = Path("tests/rv32/fixtures/esp32c61_rev100_rom.elf")
RUST = Path("crates/nocompiler-typed/src/rv32/rom.rs")
LEAN = Path("lean/NoCompiler/RV32/Check.lean")
CLI = ROOT / "target/release" / ("nocompiler.exe" if os.name == "nt" else "nocompiler")
SYMBOLS = (
    "esprv_intc_int_enable",
    "spi_flash_chip_generic_write",
    "spimem_flash_ll_set_buffer_data",
    "usb_serial_device_print_is_enabled",
    "uart_serial_tx_one_char",
    "uart_serial_tx_flush",
    "uart_serial_rx_one_char_block",
    "uart_serial_rx_one_char",
    "uart_tx_switch",
    "uart_tx_flush",
    "tlsf_check",
    "multi_heap_aligned_alloc_impl_offs",
    "uart_hal_enable_autobaud",
    "uart_hal_disable_autobaud",
    "uart_hal_txfifo_rst",
    "uart_hal_rxfifo_rst",
    "uart_hal_set_rx_stop_err",
    "uart_hal_clk_set_div",
    "uart_hal_set_parity",
    "uart_hal_set_stop_bits_num",
    "uart_hal_set_data_bits_num",
    "uart_serial_rx_intr_enable",
    "uart_serial_rx_intr_disable",
)
FRAME_COUNTS = (0, 4, 8, 10, 12)

SEGMENT = re.compile(
    r"^\(\{ segs := \[\{ base := (0x[0-9a-f]{8})#32, halves := #\[\s*"
    r"(0x[0-9a-f]{4}#16(?:,\s*0x[0-9a-f]{4}#16)*)"
    r"\s*\] \}\] \} : NoCompiler\.RV32\.Code\)\s*\Z",
    re.MULTILINE,
)


def read_segments(cli, symbols):
    for symbol in symbols:
        output = subprocess.check_output(
            [cli, "safe", "disasm", ROM, "--function", symbol, "--lean"],
            cwd=ROOT,
            encoding="utf-8",
        )
        segment = SEGMENT.search(output)
        if segment is None:
            raise ValueError(f"{symbol}: expected one RV32 Code segment from safe disasm --lean")
        yield symbol, int(segment[1], 16), [
            int(half.strip().removesuffix("#16"), 16) for half in segment[2].split(",")
        ]


def read_bodies(cli):
    rust = (ROOT / RUST).read_text(encoding="utf-8")
    pinned = re.search(r'^pub const SHA256: &str = "([0-9a-f]{64})";$', rust, re.MULTILINE)
    if pinned is None:
        raise ValueError(f"{RUST}: missing pinned ROM SHA-256")
    digest = hashlib.sha256((ROOT / ROM).read_bytes()).hexdigest()
    if digest != pinned[1]:
        raise ValueError(f"{ROM}: SHA-256 {digest} does not match {pinned[1]}")

    bodies = {}
    for symbol, entry, halves in read_segments(cli, SYMBOLS):
        if entry in bodies:
            raise ValueError(f"{symbol}: duplicate ROM entry {entry:#010x}")
        bodies[entry] = halves

    names = [f"__riscv_{kind}_{count}" for count in FRAME_COUNTS for kind in ("save", "restore")]
    helpers = {}
    entries = {}
    for symbol, entry, halves in read_segments(cli, names):
        if entry in helpers and helpers[entry][1] != halves:
            raise ValueError(f"{symbol}: alias has different bytes at {entry:#010x}")
        helpers.setdefault(entry, (symbol, halves))
        entries[symbol] = entry
    pairs = sorted({
        (entries[f"__riscv_save_{count}"], entries[f"__riscv_restore_{count}"])
        for count in FRAME_COUNTS
    })
    if len(dict(pairs)) != len(pairs):
        raise ValueError("ambiguous restore helper for a save entry")
    return sorted(bodies.items()), sorted(helpers.items()), pairs


def rows(halves, width):
    return [
        ", ".join(f"{half:#06x}" for half in halves[start:start + width])
        for start in range(0, len(halves), width)
    ]


def helper_suffixes(helpers):
    spans = {}
    for base, (_, halves) in helpers:
        end = base + 2 * len(halves)
        start, complete = spans.setdefault(end, (base, halves))
        if complete[(base - start) // 2:] != halves:
            raise ValueError(f"helper at {base:#010x} differs from the complete suffix")
    return spans


def rust_table(bodies, helpers, pairs):
    lines = [
        "/// Exact bodies accepted with fixed ROM frame helpers, as in Lean's Fn.romBody.",
        "#[rustfmt::skip]",
        "pub(super) fn frame_body(entry: u32) -> Option<&'static [u16]> {",
        "    match entry {",
    ]
    for entry, halves in bodies:
        lines.append(f"        0x{entry >> 16:04x}_{entry & 0xffff:04x} => Some(&[")
        lines.extend(f"            {row}," for row in rows(halves, 11))
        lines.append("        ]),")
    lines.extend(["        _ => None,", "    }", "}", ""])
    spans = helper_suffixes(helpers)
    for start, halves in spans.values():
        lines.append("#[rustfmt::skip]")
        lines.append(f"const HELPER_{start:X}: &[u16] = &[")
        lines.extend(f"    {row}," for row in rows(halves, 11))
        lines.append("];")
    lines.extend([
        "",
        "fn helper(base: u32) -> Option<FrameHelper> {",
        "    let (name, halves) = match base {",
    ])
    for base, (name, halves) in helpers:
        start, _ = spans[base + 2 * len(halves)]
        offset = (base - start) // 2
        lines.append(f'        {base:#010x} => ("{name}", &HELPER_{start:X}[{offset}..]),')
    lines.extend([
        "        _ => return None,",
        "    };",
        "    Some(FrameHelper { name, base, halves })",
        "}",
        "",
        "fn restore_for(save: u32) -> Option<u32> {",
        "    match save {",
    ])
    lines.extend(f"        {save:#010x} => Some({restore:#010x})," for save, restore in pairs)
    return "\n".join([*lines, "        _ => None,", "    }", "}", ""])


def lean_table(bodies, helpers, pairs):
    lines = [
        "/-- Complete bodies using fixed frame helpers in the rev 1.0 ROM. -/",
        "def romBody : Array Half :=",
    ]
    for index, (entry, halves) in enumerate(bodies):
        branch = "else if" if index else "if"
        lines.append(f"  {branch} f.entry == {entry:#010x} then")
        parcels = ",\n      ".join(rows(halves, 8))
        lines.append(f"    #[{parcels}]")
    lines.extend(["  else #[]", "", "/-- Fixed ROM fragments. Each entry uses a complete suffix. -/",
                  "def romHelper (base : Word) : Array Half :="])
    spans = helper_suffixes(helpers)
    for index, (end, (start, halves)) in enumerate(spans.items()):
        bases = [base for base, (_, hs) in helpers if base + 2 * len(hs) == end]
        cond = " || ".join(f"base == {base:#010x}" for base in bases)
        lines.append(f"  {'else if' if index else 'if'} {cond} then")
        parcels = ",\n      ".join(rows(halves, 8))
        sliced = f".extract ((base.toNat - {start:#010x}) / 2) {len(halves)}" if len(bases) > 1 else ""
        lines.append(f"    #[{parcels}]{sliced}")
    lines.extend(["  else #[]", "", "def romRestoreFor (save : Word) : Word :="])
    for index, (save, restore) in enumerate(pairs):
        lines.append(f"  {'else if' if index else 'if'} save == {save:#010x} then {restore:#010x}")
    return "\n".join([*lines, "  else 0", ""])


def replace_table(path, source, comment, generated):
    markers = list(re.finditer(
        rb"^" + re.escape(comment) + rb" (BEGIN|END) generated by "
        rb"scripts/rv32/frame-bodies\.py(\r?\n)", source, re.MULTILINE,
    ))
    if [marker[1] for marker in markers] != [b"BEGIN", b"END"]:
        raise ValueError(f"{path}: expected one pair of generated table markers")
    begin, end = markers
    body = generated.encode("ascii").replace(b"\n", begin[2])
    return source[:begin.end()] + body + source[end.start():]


def write_update(path, original, updated):
    output = tempfile.NamedTemporaryFile(dir=path.parent, delete=False)
    temporary = Path(output.name)
    try:
        with output:
            output.write(updated)
        temporary.chmod(path.stat().st_mode)
        if path.read_bytes() != original:
            raise ValueError(f"{path}: changed during generation, rerun --write")
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nocompiler", type=Path, default=CLI, help="built nocompiler executable")
    parser.add_argument("--write", action="store_true", help="update both tables from the ROM ELF")
    args = parser.parse_args()

    try:
        bodies, helpers, pairs = read_bodies(args.nocompiler.resolve())
        changes = []
        for path, comment, generated in (
            (RUST, b"//", rust_table(bodies, helpers, pairs)),
            (LEAN, b"--", lean_table(bodies, helpers, pairs)),
        ):
            original = (ROOT / path).read_bytes()
            updated = replace_table(path, original, comment, generated)
            if original != updated:
                changes.append((path, original, updated))

        if changes and not args.write:
            paths = ", ".join(path.as_posix() for path, _, _ in changes)
            raise ValueError(f"generated tables differ in {paths}; rerun with --write")
        for path, original, updated in changes:
            write_update(ROOT / path, original, updated)
            print(f"Updated {path.as_posix()}")
        print(f"Checked {len(bodies)} ROM frame bodies and {len(pairs)} helper pairs in Rust and Lean")
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"frame-bodies: {exc}\n")


if __name__ == "__main__":
    main()
