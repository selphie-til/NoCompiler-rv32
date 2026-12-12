#!/usr/bin/env python3
"""Count why the RV32 checker (`nocompiler safe check|prove`) would refuse each function of a firmware ELF.

Run from anywhere, with isolated mode:

    python3 -I scripts/rv32/coverage.py [ELF] [--rom ROM.elf] [--no-build] [--dump FILE] [--json OUT]
                                          [--list FAMILY] [--show NAME ...] [--indirect]

It builds and runs `crates/nocompiler-rv/examples/rv32_dump.rs`, which reads the ELF with the same
decoder as the checker and the Lean model (`nocompiler_rv::rv32`), then classifies every function.
Nothing here checks or proves anything: the classification is a model of the checker's rules written
out in this file (see `docs/rv32/coverage.md`, "分からないこと"), so it can be wrong in either
direction. `--dump FILE` reuses a dump instead of running the example.

`--rom ROM.elf` (unit U17d) reads the ROM image too, as `safe check --rom` does (U17a, U17b): its
functions and jump-table entries join the world as functions of their own, classified by the same
rules, so a call to a ROM function is a call to a function with blockers and capabilities like any
other (the jump-table entry is a tail call to its implementation, U12), and the ROM's objects that
a `global` line may name (U17b: every byte in the ROM's data, read-write from
`dram0_rtos_reserved_start` up; or in the mask ROM outside its code, read-only) hold accesses at
constant addresses. A call into the ROM that is no entry and no function stays `CALL:rom`. The
counts are of the firmware's functions; the ROM's are counted apart.

The blockers a function can have (each is a string `FAMILY:detail`):

    PROFILE   an instruction outside RV32IMC and Zicsr (A, fence, ecall, wfi, ebreak, mret, Zcmp, Zb, ...)
    CSR       (unit U19d) a CSR instruction on a live path that reads a CSR outside `csrRead` or writes one
              outside `csrWrite` (`lean/NoCompiler/RV32/Step.lean`, read from the source): `CSR:NAME`, the
              CSR's name in ESP32-C61 TRM v1.0, section 2.5.1 (`CSR:0x...` for a number without one). The
              encoding decides whether it reads or writes (`CsrOp.reads`, `CsrOp.writes`), not the value
    SELECT    `--function NAME` cannot select the symbol (size 0, name used twice)
    RULE      an instruction the rule table `Instr.effect` has no rule for (lui, andi, sub, ...)
    PERIPH    an access to the peripheral window 0x60000000..0x600cffff (TRM v1.0, table 5.3-1) through a
              constant base that the checker refuses: a store that is not a 4-aligned word inside the window
              or whose address has an index (`PERIPH:store`), a `sw` of such a word in a block of `ioDeny`
              (`PERIPH:store-deny`; `PERIPH:store-deny-modem` for the denied words of MODEM_SYSCON,
              MODEM_LPCON and I2C_ANA_MST, 0x600a9c00..0x600affff, all but the clock registers U18c opened,
              and `PERIPH:store-deny-gap` for 0x6009b000..0x600a9bff, the reserved bytes between CPU_APM's
              4 KB and MODEM_SYSCON), or a load that is not a 4-aligned word inside
              the window or whose address has an index (`PERIPH:load`). A `lw` of a word of the window at a
              constant address is not a blocker (U14b, `ioLoadOk`), nor is a `sw` of one outside `ioDeny`
              (U14c, `ioStoreOk`), nor a `lui` or `auipc` that builds a window constant (the checker types it
              as a constant)
    GLOBAL    a load or store at a constant address outside the window (gp is the constant `__global_pointer$`,
              which `in gp` says, unit U15c) that a `global SYM ro|rw` line cannot cover (U15a): no data
              object (`STT_OBJECT`, size > 0, in a section) holds it (`GLOBAL:outside`: ROM-used SRAM words, the
              ROM, bytes without a symbol; out of scope by the design's question 6), a store to an object
              whose section is not writable (`GLOBAL:ro-store`), a misaligned word or half-word
              (`GLOBAL:misaligned`), or an indexed access inside a loop whose exit compares the index with a
              word read from memory (`GLOBAL:value`: the bound is a value of a global, which the checker does
              not know; `fix_cache_generation_overflow`). `GLOBAL:gp` is a gp-relative access when the ELF has
              no `__global_pointer$`. An access an object holds is no blocker, indexed or not (the `.ann`
              bounds the index, as for an argument pointer)
    GP        an instruction that writes gp (`[gp]`, unit U15c: gp is never written)
    MEM       a load or store whose base is a pointer a callee returned (`MEM:returned-ptr`), or of unknown
              origin (`MEM:unknown-base`), or a pointer read from memory that no word field types (unit
              U18d): read at a constant address (`MEM:loaded-ptr-global`: a global, whose bytes may change
              after any step, so it has no fields, the design's (d)), or rooted at no argument
              (`MEM:loaded-ptr-other`: a stack slot the model lost, a returned pointer, an indexed address,
              two roots met at a join). A pointer read through a chain of words at constant offsets from an
              argument is no blocker: frozen word fields of the argument's borrow type it (U18a, U18b),
              unless the function stores into such a word (`MEM:loaded-ptr-store`: fields that change, (a2)).
              A function with fields may call since U22b (`MEM:loaded-ptr-call`, U18a's `fieldless`, is gone
              since U22d). Where the pointer points (`ioDeny`, U18c) the model does not see:
              `FIXTURE_MODEL_ONLY`
    CALL      a call to ROM / through a register / to an unknown address / to a noreturn function / recursion
              (a noreturn call that an entry constraint can rule out, U11, is not a blocker: `dead_points`).
              A live call or jump to a stop (unit U20b: the firmware's `abort` and `__assert_func`, by address,
              `STOP_NAMES`) is no blocker either but `CALL:stop`: the path ends there and the function may
              stop (`proved_may_stop`); a caller holds its callees' stops (U20c). `CALL:noreturn` is what is
              left: the ROM's `abort` and `__assert_func`, `esp_restart`, `software_reset*`, the panic path,
              and a function that never returns because every path ends at a stop (its callers; it needs
              `ensures false` itself, and the checker refuses a call to such a callee, the design's question 7)
    TAIL      a jump out of the symbol without linking, to the ROM or to no function of the ELF (a tail
              call to a function of the ELF, U12, is not a blocker: its target joins the callees, and sp
              must be the entry sp at the jump, as at `ret`)
    JUMP      a jump through a register that is not `ret` (jump table or register tail call)
    CTRL      a branch out of the symbol, or control that falls off its end (`CTRL:out`). A backward
              branch or jump to a shared tail that cannot reach it is no blocker (unit U16: the record
              calls the tail's points a tail, `Fn.tails`, and the edge needs no loop; counted as
              `back_tails`)
    LOOP      a loop that steps a kept register (`LOOP:kept`, below), the one blocker of this family since unit U23d.
              The other four are marks, no blockers (`MAY_LOOP`, `Unit.own_loops`, by loop head): a `partial`
              function keeps such a loop with an `inv` without `decreases` (U23b), and it and every caller are
              `partial`, `proved_may_loop` (`Unit.partial`, U23c), as a stop gives `proved_may_stop`. Until U23d
              they were blockers, as follows.
              A loop whose every branch compares only words read at a constant address (the window or a
              global) in the same pass, through masks and shifts by constants (`LOOP:poll`, unit U17d): a
              wait for a status bit or a flag. The model reads every such word as arbitrary, so no measure
              exists and the checker refuses the back edge (`[rank]`, `rtc_clk_cpu_freq_to_xtal`). An operand
              that is a constant at the branch is no read (since U21d: `li a3, 1` before the loop head, which the
              loop does not write, `spi_flash_encryption_hal_done`). The same
              wait through a pointer read from memory that the loop does not write (`LOOP:poll-loaded`,
              U18d: `spi_flash_hal_poll_cmd_done`). A loop that carries a pointer and reads it through itself
              (`p = p->next`), branching on it or on a word read through it (`LOOP:list`, U18d): its length
              is a property of memory, no measure of the point's variables. A loop (a live backward
              branch or jump that is no U16 tail, and the instructions between its target and it) with a
              CSR instruction that reads its CSR (`LOOP:counter`, unit U19d): the read is an arbitrary
              word after every step (U19a), so a loop that waits for a counter (`ets_delay_us` waits for
              `mcycle`) has no measure. Like the `--assume` screen (U19b), any CSR read in the loop
              counts, whether a branch looks at it or not. A loop that steps a kept register (s0 to s11: every
              write to it in the natural loop adds to it, `addi s0, s0, 1`) and needs its value from the loop
              head, in a branch that leaves the loop or as the base of a load or store (`LOOP:kept`, unit U21d):
              `inv` cannot type a kept register and a register the loop writes is any word at the head, so the
              counter has no bound and no measure (`[edge] ... i >= 0 does not follow`, `esp_mspi_pin_reserve`)
    JOIN      (unit U22d) a kept register (s0 to s11) that the edges into a forward join give different types
              and that then needs one, itself or through arithmetic: as a base, or in an argument register of a
              call or a jump out (`JOIN:kept`). The join makes it any word and a `join` cannot type a kept
              register (the U22 design's question 9: recorded, the checker is unchanged). A heuristic
    FRAME     a variable sp adjust, an inconsistent or out-of-frame use of sp, or a stack address that a
              callee borrows where the checker cannot lend it (`FRAME:addr-escape`, unit U22c, L3): at a tail
              call, an indexed address, one outside the frame above the call's sp, or to a callee that may
              keep a pointer it borrows (`Fn::keeps_borrow`, LEND-1); or a stack address passed to a callee
              the model does not see (a register, the ROM without `--rom`). Since U22d a stack address stored
              to memory or passed to a callee that does not borrow it is no blocker (the U22 design: the
              second measured, the first not run)
    CALLEE    (derived) a direct callee that is itself blocked, or a call cycle. A callee with global
              variables is no blocker (U15b: the caller names them too). A callee that borrows an argument
              (uses it as the base of a load or a store, itself or through its own callees) is lent what the
              caller passes there (unit U22, `lend`): the caller's own argument (U22a) or a pointer read from
              a field of one (U22b) is no blocker, nor is a stack address (U22c, `FRAME`); a global
              (`CALLEE:cap-global`, L4), a returned pointer (`CALLEE:cap-returned`), a pointer read at a
              constant address or rooted at no argument (`CALLEE:cap-loaded`) or any other word
              (`CALLEE:cap-unknown`) is, and so is a callee whose read-write borrow has word fields
              (`CALLEE:cap-rw-fields`, `lendCap`)
"""

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from fnmatch import fnmatch

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEFAULT_ELF = os.path.join(ROOT, "tests/rv32/fixtures/esp32c61.elf")
M32 = 0xFFFFFFFF
ZERO, RA, SP, GP, TP = 0, 1, 2, 3, 4
ARG_REGS = range(10, 18)
S_REGS = [8, 9] + list(range(18, 28))
TEMP_REGS = [5, 6, 7] + list(range(28, 32))

PERIPH = (0x6000_0000, 0x600D_0000)


def read_io_deny():
    """The blocks no store may write, `(name, base, size)`: `ioDeny` of `lean/NoCompiler/RV32/Step.lean`,
    read from the source so that the model cannot drift from the table the theorem states."""
    with open(os.path.join(ROOT, "lean/NoCompiler/RV32/Step.lean"), encoding="utf-8") as fh:
        text = fh.read()
    body = text[text.index("def ioDeny : List Region :="):]
    body = body[:body.index("\n\n")]
    blocks = [(m.group(3), int(m.group(1), 16), int(m.group(2), 16))
              for m in re.finditer(r"⟨(0x[0-9A-Fa-f]+), (0x[0-9A-Fa-f]+)⟩\s*\]?\s*-- (\w+)", body)]
    assert len(blocks) == 29, blocks
    return blocks


IO_DENY = read_io_deny()


def read_csr_tables():
    """`csrRead` and `csrWrite` of `lean/NoCompiler/RV32/Step.lean` (unit U19a), read from the source as
    `ioDeny` is."""
    with open(os.path.join(ROOT, "lean/NoCompiler/RV32/Step.lean"), encoding="utf-8") as fh:
        text = fh.read()

    def table(name):
        m = re.search(r"def " + name + r" : List \(BitVec 12\) := \[([^\]]*)\]", text)
        return {int(x, 16) for x in m.group(1).split(",")}
    rd, wr = table("csrRead"), table("csrWrite")
    assert rd and wr, (rd, wr)
    return rd, wr


CSR_READ, CSR_WRITE = read_csr_tables()
# The names of the CSRs the firmware and the ROM touch (ESP32-C61 TRM v1.0, section 2.5.1)
CSR_NAMES = {0x300: "mstatus", 0x304: "mie", 0x305: "mtvec", 0x307: "mtvt", 0x340: "mscratch", 0x341: "mepc",
             0x342: "mcause", 0x343: "mtval", 0x344: "mip", 0x345: "mnxti", 0x347: "mintthresh",
             0x7A0: "tselect", 0x7A1: "tdata1", 0x7A2: "tdata2", 0x7A5: "tcontrol", 0x7C1: "mhcr",
             0x7E1: "mexstatus", 0xB00: "mcycle", 0xC00: "cycle", 0xF14: "mhartid", 0xFB1: "mintstatus"}
# PMP (`pmpcfgn`, `pmpaddrn`) and PMA (`pma_cfgn`, `pma_addrn`) are one name each: one blocker per function
CSR_NAMES.update({0x3A0 + n: "pmp" for n in range(0x20)})
CSR_NAMES.update({0xBC0 + n: "pma" for n in range(0x20)})


def csr_name(c):
    return CSR_NAMES.get(c, f"{c:#x}")


def csr_reads(i):
    """`CsrOp.reads`: `csrrs`, `csrrc` and their immediate forms always read; `csrrw[i]` when rd is not x0."""
    return not i.op.startswith("csrrw") or i.rd != 0


def csr_writes(i):
    """`CsrOp.writes`: `csrrw[i]` always writes; the others when rs1 (or uimm, in the same field) is not 0."""
    return i.op.startswith("csrrw") or i.rs1 != 0


def csr_refusal(i):
    """The blocker of a CSR instruction the tables do not allow (`InstrOk`, `csrOk`), or None."""
    if (csr_reads(i) and i.imm not in CSR_READ) or (csr_writes(i) and i.imm not in CSR_WRITE):
        return "CSR:" + csr_name(i.imm)
    return None
# Parts of the span of `ioDeny` from CPU_APM to PMU's base (0x6009a000..0x600affff), counted apart: the
# denied ranges of MODEM_SYSCON (0x600a9c00), MODEM_LPCON (0x600af000) and I2C_ANA_MST (0x600af800), the
# bases of `soc/esp32c61/include/modem/reg_base.h` (since U18c a store may write their clock registers,
# which no entry covers, so `deny_of` gives them no blocker); and the reserved addresses between CPU_APM's
# 4 KB (TRM table 5.3-2) and MODEM_SYSCON, which the CPU_APM entry covers.
DENY_MODEM = (0x600A_9C00, 0x600B_0000)
DENY_GAP = (0x6009_B000, 0x600A_9C00)


def deny_of(ea):
    """The blocker of a `sw` of the window word at `ea`: None if `ioStoreOk` allows it."""
    for name, b, n in IO_DENY:
        if not (ea + 4 <= b or b + n <= ea):
            if rng(ea, DENY_MODEM):
                return "PERIPH:store-deny-modem", name
            if rng(ea, DENY_GAP):
                return "PERIPH:store-deny-gap", name
            return "PERIPH:store-deny", name
    return None
ROM = (0x4000_0000, 0x4080_0000)
SRAM = (0x4080_0000, 0x4200_0000)
FLASH = (0x4200_0000, 0x4400_0000)

# Names of functions that never return, by their declaration (`noreturn`) in ESP-IDF or newlib. The
# list is short on purpose: a function that only has "panic" or "abort" in its name often returns
# (`panic_print_str`). The functions that call one of these and never return are found by structure
# (`build`).
NORETURN_NAMES = {
    "abort", "__assert_func", "__assert", "esp_system_abort", "panic_abort", "_exit", "exit",
    "esp_restart", "esp_restart_noos", "esp_restart_noos_dig", "__stack_chk_fail",
    "xt_unhandled_exception", "panic_restart", "esp_panic_handler", "panicHandler", "_panic_handler",
    # (unit U17a) the ROM functions that reset the chip: their bytes return, the chip does not, and
    # `safe check --rom` refuses them by name (crates/nocompiler-typed/src/rv32/rom.rs); the firmware
    # names their jump-table entries `esp_rom_software_reset_system` and `esp_rom_software_reset_cpu`
    "software_reset", "software_reset_cpu", "esp_rom_software_reset_system",
    "esp_rom_software_reset_cpu",
}
# (unit U20b) The stops: a live call or jump to one ends its path, and the function's theorem is
# `MeetsStop` (`proved_may_stop`). By address: the firmware's function of each name (`rv32::STOPS`, one
# `STT_FUNC` symbol each; none or two is no stop), never the ROM's of the same name. A stop stays a
# noreturn function for the dataflow (its call has no successor, as in the checker), so it is not a
# blocker but `CALL:stop`, kept apart from the blockers (`Unit.own_stops`)
STOP_NAMES = ("abort", "__assert_func")
# (unit U23d) The loops a `partial` function keeps without a measure (U23b: an `inv` without `decreases`; U23c: the
# `mcycle` wait, `mcycle` in csrRead): no blockers, but marks by loop head (`Unit.own_loops`) that make the function
# and every caller `partial`, the result `proved_may_loop` (`Unit.partial`), as a stop makes it `proved_may_stop`
MAY_LOOP = ("LOOP:poll", "LOOP:poll-loaded", "LOOP:list", "LOOP:counter")

# The instructions `Instr.effect` (crates/nocompiler-typed/src/rv32/check.rs) has a rule for: since U10
# every register-writing instruction of RV32IM (docs/rv32/u10-arith.md).
RULE_IOP = {"addi", "slti", "sltiu", "xori", "ori", "andi"}
RULE_SHIFT = {"slli", "srli", "srai"}
RULE_ROP = {"add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
            "mulhsu", "mulhu", "div", "divu", "rem", "remu"}

# The groups of blockers that one new rule would remove, for the ranking. Patterns are fnmatch.
INDIRECT = ["CALL:reg", "JUMP:*"]
GROUPS = [
    ("peripheral loads the checker refuses (indexed, not a word)", ["PERIPH:load"]),
    ("peripheral stores the checker refuses (indexed, not a word)", ["PERIPH:store"]),
    ("peripheral stores to the denied words of MODEM_SYSCON, MODEM_LPCON and I2C_ANA_MST", ["PERIPH:store-deny-modem"]),
    ("peripheral stores to ioDeny, all", ["PERIPH:store-deny*"]),
    ("peripheral registers, all", ["PERIPH:*"]),
    ("globals outside the data objects (ROM-used SRAM words, ROM, unnamed bytes)", ["GLOBAL:outside"]),
    ("globals whose index a value read from memory bounds (invariants on global values)", ["GLOBAL:value"]),
    ("globals, all that remain", ["GLOBAL:*"]),
    ("writes to gp", ["GP:*"]),
    ("ROM callee contracts", ["CALL:rom", "TAIL:rom"]),
    ("register calls and jump tables", INDIRECT),
    ("noreturn callees that are no stop (ROM, esp_restart, panic path, callees that always stop)", ["CALL:noreturn"]),
    ("stack address escaping (Frame.addr)", ["FRAME:addr-escape"]),
    ("lending a callee what U22 does not (all CALLEE:cap-*)", ["CALLEE:cap-*"]),
    ("lending a global to a callee (L4, question 3)", ["CALLEE:cap-global"]),
    ("lending a pointer a callee returned", ["CALLEE:cap-returned"]),
    ("lending a pointer read at a constant address or rooted at no argument", ["CALLEE:cap-loaded"]),
    ("lending a word of unknown origin", ["CALLEE:cap-unknown"]),
    ("lending a read-write range with word fields", ["CALLEE:cap-rw-fields"]),
    ("lending to callees, all: the lines above and stack addresses", ["CALLEE:cap-*", "FRAME:addr-escape"]),
    ("loaded pointers read at a constant address (fields of globals, (d))", ["MEM:loaded-ptr-global"]),
    ("loaded pointers through fields the function writes (fields that change, (a2))", ["MEM:loaded-ptr-store"]),
    ("loaded pointers rooted at no argument (stack slots, joins, returned pointers)", ["MEM:loaded-ptr-other"]),
    ("loaded pointers, all that remain", ["MEM:loaded-ptr-*"]),
    ("loops that step a kept register (s0-s11 in inv)", ["LOOP:kept"]),
    ("kept registers that differ at a join (s0-s11 in join)", ["JOIN:kept"]),
    ("kept registers in inv and join", ["LOOP:kept", "JOIN:kept"]),
    ("pointers a callee returned (postconditions with capabilities)", ["MEM:returned-ptr"]),
    ("pointers of unknown origin (more inference)", ["MEM:unknown-base"]),
    ("variable or inconsistent sp", ["FRAME:variable", "FRAME:inconsistent"]),
    ("profile: A (Zaamo, Zalrsc)", ["PROFILE:A"]),
    ("CSR accesses outside the tables (csrRead, csrWrite)", ["CSR:*"]),
    ("profile: fence / ecall / wfi / ebreak / mret", ["PROFILE:fence", "PROFILE:ecall-priv"]),
    ("CSR, fence and the rest of SYSTEM (U18's row without LOOP:counter, a mark since U23d)",
     ["CSR:*", "PROFILE:fence", "PROFILE:ecall-priv"]),
    ("profile: Zcmp / Zcb / Zcmt / Zb", ["PROFILE:Zcmp", "PROFILE:Zcb", "PROFILE:Zcmt", "PROFILE:Zb"]),
    # (U23d) the ROM's register save and restore called with `jal t0` (the U23 design's question 9: another unit)
    ("ROM calls of the register save and restore through jal t0", ["RULE:jal-link"]),
]
# The order of the "first blocker". The checker meets the rule table early (`RULE`), but a missing
# arithmetic rule is the cheapest thing to add, so the second order puts it last to show what is left.
GREEDY = {
    "peripheral registers, all",
    "globals, all that remain", "ROM callee contracts",
    "register calls and jump tables", "noreturn callees that are no stop (ROM, esp_restart, panic path, callees that always stop)",
    "stack address escaping (Frame.addr)",
    "lending a global to a callee (L4, question 3)", "lending a pointer a callee returned",
    "lending a pointer read at a constant address or rooted at no argument", "lending a word of unknown origin",
    "lending a read-write range with word fields",
    "loaded pointers read at a constant address (fields of globals, (d))",
    "loaded pointers through fields the function writes (fields that change, (a2))",
    "loaded pointers rooted at no argument (stack slots, joins, returned pointers)",
    "pointers a callee returned (postconditions with capabilities)",
    "pointers of unknown origin (more inference)", "variable or inconsistent sp",
    "CSR accesses outside the tables (csrRead, csrWrite)", "profile: fence / ecall / wfi / ebreak / mret",
    "loops that step a kept register (s0-s11 in inv)", "kept registers that differ at a join (s0-s11 in join)",
}
ORDER = ["PROFILE", "CSR", "SELECT", "RULE", "GP", "PERIPH", "CTRL", "JUMP", "TAIL", "CALL", "FRAME", "GLOBAL", "MEM", "LOOP", "JOIN",
         "CALLEE"]
ORDER_HARD = ["PROFILE", "CSR", "SELECT", "GP", "PERIPH", "CTRL", "JUMP", "TAIL", "CALL", "FRAME", "GLOBAL", "MEM", "LOOP", "JOIN",
              "CALLEE", "RULE"]
STT_OBJECT = 1
GP_SYM = "__global_pointer$"


def rng(v, r):
    return r[0] <= v < r[1]


def addr_like(v):
    return v is not None and 0x4000_0000 <= v < 0x8000_0000


def addr_class(v):
    if rng(v, PERIPH):
        return "periph"
    if rng(v, ROM):
        return "rom"
    if rng(v, SRAM):
        return "sram"
    if rng(v, FLASH):
        return "flash"
    return "other"


# ---------------------------------------------------------------- the dump

class Insn:
    __slots__ = ("pc", "len", "kind", "op", "rd", "rs1", "rs2", "imm")

    def __init__(self, f):
        self.pc = int(f[1], 16)
        self.len = int(f[2])
        self.kind = f[3]
        self.op = f[4]
        self.rd = None if f[5] == "-" else int(f[5])
        self.rs1 = None if f[6] == "-" else int(f[6])
        self.rs2 = None if f[7] == "-" else int(f[7])
        self.imm = int(f[8])


class Sym:
    def __init__(self, name, addr, size, status, rom=False):
        self.name, self.addr, self.size, self.status = name, addr, size, status
        self.insns, self.xs = [], []
        self.rom = rom  # a function of the ROM image (`--rom`), not of the firmware


# The ROM image (`crates/nocompiler-typed/src/rv32/rom.rs`, unit U17b): its data, the part of it that
# stays the ROM's after start-up, and the mask ROM.
ROM_DATA = (0x4084_E670, 0x4085_0000)
ROM_HEAP_END = 0x4084_F5C8
ROM_MASK = (0x4000_0000, 0x4004_0000)


def rom_parts(syms, objs, stubs):
    """The ROM image's functions, jump-table entries and nameable objects, to join the firmware's world.

    An entry is a 4-byte function of one instruction, `jal zero, target` (U17a), a tail call to its
    implementation. An object joins when `rom::Rom::global` would accept a `global` line naming it:
    every byte in the ROM's data, writable when at or above `dram0_rtos_reserved_start`, or every byte
    in the mask ROM outside an executable section, read-only. The section's flags decide nothing else
    (U17b: `.rodata.interface` is writable, `.bss_ets` is below the reserved part)."""
    for s in syms:
        s.rom = True
    for name, addr, target in stubs:
        s = Sym(name, addr, 4, "ok", rom=True)
        s.insns.append(Insn(["I", f"{addr:#x}", "4", "jal", "jal", "0", "-", "-", str(target - addr)]))
        syms.append(s)
    out = []
    for a, n, name, kind, w, x in objs:
        if kind != STT_OBJECT or n <= 0:
            continue
        if ROM_DATA[0] <= a and a + n <= ROM_DATA[1]:
            out.append((a, n, name, kind, a >= ROM_HEAP_END, False))
        elif ROM_MASK[0] <= a and a + n <= ROM_MASK[1] and not x:
            out.append((a, n, name, kind, False, False))
    return syms, out


def read_dump(path):
    syms, rom, objs, stubs = [], {}, [], []
    cur = None
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        t = f[0]
        if t == "F":
            cur = Sym(f[1], int(f[2], 16), int(f[3]), f[4])
            syms.append(cur)
        elif t == "I":
            cur.insns.append(Insn(f))
        elif t == "X":
            cur.xs.append((int(f[1], 16), int(f[2]), f[3], f[4]))
        elif t == "R":
            rom[int(f[2], 16)] = f[1]
        elif t == "O":
            # name, address, size, symbol type, and (since U15d) whether the section is writable
            # name, address, size, symbol type, whether the section is writable (since U15d) and
            # executable (since U17d)
            objs.append((int(f[2], 16), int(f[3]), f[1], int(f[4]), len(f) > 5 and f[5] == "1",
                         len(f) > 6 and f[6] == "1"))
        elif t == "S":
            # a ROM jump-table entry (U17a): name, address, the target of its `jal zero`
            stubs.append((f[1], int(f[2], 16), int(f[3], 16)))
    return syms, rom, sorted(objs), stubs


def run_dump(elf, build, name="rv32_coverage_dump.tsv"):
    if build:
        subprocess.run(
            ["cargo", "build", "--locked", "--release", "-p", "nocompiler-rv", "--example", "rv32_dump"],
            cwd=ROOT, check=True)
    exe = os.path.join(ROOT, "target/release/examples/rv32_dump")
    out = subprocess.run([exe, elf], check=True, capture_output=True, text=True).stdout
    path = os.path.join(os.environ.get("TMPDIR", "/tmp"), name)
    with open(path, "w") as fh:
        fh.write(out)
    return path


# ---------------------------------------------------------------- profile of an undecodable parcel

def classify_x(lo_s, hi_s):
    lo = int(lo_s, 16)
    if lo & 3 != 3:
        q, f3 = lo & 3, lo >> 13
        if lo == 0:
            return "PROFILE:illegal"
        if q == 0:
            if f3 == 4:
                return "PROFILE:Zcb"
            if f3 in (1, 3, 5, 7):
                return "PROFILE:float"
        if q == 1 and f3 == 4 and (lo >> 10) & 3 == 3 and (lo >> 12) & 1 == 1:
            return "PROFILE:Zcb"
        if q == 2 and f3 == 5:
            top = (lo >> 8) & 0xFF
            if top in (0xB8, 0xBA, 0xBC, 0xBE, 0xAC, 0xA8):
                return "PROFILE:Zcmp"
            if top == 0xA0 or (lo >> 10) & 0x3F == 0x28:
                return "PROFILE:Zcmt"
            return "PROFILE:float"
        if q == 2 and f3 in (1, 3, 7):
            return "PROFILE:float"
        return "PROFILE:other"
    if hi_s == "-":
        return "PROFILE:other"
    w = int(hi_s, 16) << 16 | lo
    opc, f3 = w & 0x7F, (w >> 12) & 7
    if opc == 0x73:
        # the CSR instructions decode (U19a) and are `I` lines (U19d); funct3 4 is no instruction
        return "PROFILE:ecall-priv" if f3 == 0 else "PROFILE:other"
    if opc == 0x0F:
        return "PROFILE:Zifencei" if f3 == 1 else "PROFILE:fence"
    if opc == 0x2F:
        return "PROFILE:A"
    if opc in (0x07, 0x27, 0x43, 0x47, 0x4B, 0x4F, 0x53):
        return "PROFILE:float"
    if opc in (0x33, 0x13):
        f7 = w >> 25
        if opc == 0x33 and f7 in (0x10, 0x05, 0x30, 0x24, 0x34, 0x14, 0x04) or \
           opc == 0x33 and f7 == 0x20 and f3 in (4, 6, 7) or \
           opc == 0x13 and (w >> 26) in (0x0C, 0x05, 0x09, 0x0D, 0x12, 0x1A, 0x0A):
            return "PROFILE:Zb"
        return "PROFILE:other"
    return "PROFILE:other"


# ---------------------------------------------------------------- abstract values of registers

# A kind is a tuple (tag, value). Tags:
#   ARG i     argument register i (a pointer or a number) plus a constant
#   ARGX i    the same, plus something not constant
#   SPA c     the entry sp plus c (c is entry-relative: the frame is c < 0)
#   SPX       a stack address with an index
#   CONST v   a known 32-bit constant (an address when addr_like)
#   CONSTX v  a known address plus an index
#   GP, GPX   gp plus a constant / plus an index
#   LOADED r  a word read from memory (a pointer that has a field), with the root `r` of the address
#             it was read from (U18d): a path `("arg", i, off1, ..., offk)` (the word at `off1` of
#             argument i, then the word at `off2` of that, ...; the fields of a borrow of the signature
#             can give it a type, U18), "glob" (a constant address: a global, the ROM, gp), "other" (a
#             stack slot the model lost, a returned pointer, an indexed address) or "mixed" (two roots
#             met at a join, or a path deeper than `MAX_PATH`)
#   RET       a0 or a1 after a call
#   RA        the entry ra
#   UNK       anything else
UNK = ("UNK", None)
MAX_PATH = 3
RETV = ("RET", None)
TY = ("TY", None)  # a number the type system knows: a linear form of typed values
# A fresh bounded word that `Form.tyx` relates to no operand: `slt*`, a mask other than the low bits,
# and a mask of the low bits or `remu` of a word the type system does not know (a word read from
# memory, the peripheral window included). It is typed (it has a variable), but its facts do not
# mention the entry's variables, so a branch on it does not rule a path out (`FACT_KINDS`).
TYF = ("TYF", None)
CSR_KIND = TYF  # what a CSR read gives (U19d)

# How the instructions are modelled (`--rules`).
#   strict   what `Form.tyx` (RV32/Check.lean) does since U10: `lui` a constant, `sub`, `xori -1`, `sll`
#            and `mul` by a constant linear forms; a mask of the low bits, `slt*`, `remu` by a constant
#            a small bounded fresh variable (TY); a mask `-2^k` of a pointer is `p - x`, `0 <= x < 2^k`
#            (still that pointer, indexed); every other result (`or`, `xor`, `ori`, `srl*`, `sra*`,
#            `div*`, `rem`, `mulh*`, other masks) a fresh word with no relation to the operands.
#   lenient  the result keeps the operands' provenance (a masked pointer is still that pointer) and
#            constants fold through every instruction. An upper bound.
STRICT = True


def const(v):
    return ("CONST", v & M32)


def low_mask(m):
    """`m` is `2^k - 1`, `k <= 32` (`lowK`)."""
    return 0 <= m <= M32 and (m & (m + 1)) == 0


def high_mask(m):
    """`m` is `2^32 - 2^k`, `k <= 32` (`highK`)."""
    n = (1 << 32) - m
    return 0 < n <= (1 << 32) and (n & (n - 1)) == 0


def strict_iop(i, a):
    """The kind `Form.tyx` gives `rd` for an immediate instruction other than `addi`."""
    if i.op == "andi":
        m = i.imm & M32
        if low_mask(m):
            return TY if typed(a) else TYF
        if 0 <= i.imm:
            return TYF
        if high_mask(m) and typed(a):
            return xver(a) if pointerish(a) else TY
        return UNK
    if i.op == "xori" and i.imm == -1 and typed(a):
        return const(~a[1]) if is_const(a) else TY
    if i.op in ("slti", "sltiu"):
        return TYF
    return UNK


def strict_rop(i, a, b):
    """The kind `Form.tyx` gives `rd` for a register instruction other than `add`/`sub`."""
    op = i.op
    if op == "sll":
        if is_const(b) and typed(a):
            return const(a[1] << (b[1] & 31)) if is_const(a) else TY
        return UNK
    if op in ("slt", "sltu"):
        return TYF
    if op == "mul":
        if is_const(a) and is_const(b):
            return const(a[1] * b[1])
        if (is_const(a) and typed(b)) or (is_const(b) and typed(a)):
            return TY
        return UNK
    if op == "and":
        for x, m in ((a, b), (b, a)):
            if is_const(m):
                if low_mask(m[1]):
                    return TY if typed(x) else TYF
                if high_mask(m[1]) and typed(x):
                    return xver(x) if pointerish(x) else TY
                return UNK
        return UNK
    if op == "remu" and is_const(b) and b[1] != 0:
        return TY if low_mask(b[1] - 1) and typed(a) else TYF
    return UNK


def sgn(v):
    """A 32-bit constant as a signed number: an offset from a stack address."""
    return v - (1 << 32) if v & 0x8000_0000 else v


def xver(k):
    t = k[0]
    if t in ("ARG", "ARGX"):
        return ("ARGX", k[1])
    if t in ("SPA", "SPX"):
        return ("SPX", None)
    if t in ("GP", "GPX"):
        return ("GPX", None)
    if t == "CONST":
        return ("CONSTX", k[1]) if addr_like(k[1]) else UNK
    if t == "CONSTX":
        return k
    if t in ("LOADED", "RET"):
        return k
    return UNK


def typed(k):
    return k[0] in ("ARG", "ARGX", "CONST", "CONSTX", "SPA", "SPX", "GP", "GPX", "TY", "TYF")


def fresh_of(a, b):
    """The kind of a result that has a fresh operand: a loaded or returned pointer stays that."""
    lds = [k for k in (a, b) if k[0] == "LOADED"]
    if lds:
        return lds[0] if lds[0] == lds[-1] else ("LOADED", "mixed")
    for k in (a, b):
        if k[0] == "RET":
            return RETV
    return UNK


def scalar_like(k):
    return k[0] in ("TY", "TYF") or (k[0] == "CONST" and not addr_like(k[1]))


def pointerish(k):
    return k[0] in ("ARG", "ARGX", "SPA", "SPX", "GP", "GPX", "CONSTX") or (k[0] == "CONST" and addr_like(k[1]))


def is_const(k):
    return k[0] == "CONST"


def join_kind(a, b):
    if a == b:
        return a
    ta, tb = a[0], b[0]
    if ta in ("ARG", "ARGX") and tb in ("ARG", "ARGX") and a[1] == b[1]:
        return ("ARGX", a[1])
    if ta in ("SPA", "SPX") and tb in ("SPA", "SPX"):
        return ("SPX", None)
    if ta in ("GP", "GPX") and tb in ("GP", "GPX"):
        return ("GPX", None)
    if ta in ("CONST", "CONSTX") and tb in ("CONST", "CONSTX") and addr_like(a[1]) and addr_like(b[1]):
        return ("CONSTX", a[1])
    if ta == "LOADED" and tb == "LOADED":
        return ("LOADED", "mixed")
    if STRICT and a == TYF and b == TYF:
        return TYF
    if STRICT and scalar_like(a) and scalar_like(b):
        return TY  # a loop counter: an annotation types it
    return UNK


def loaded_from(b, off):
    """The kind of the word a `lw` reads at `off` from a base of kind `b` (U18d): its root."""
    t = b[0]
    if t == "ARG":
        return ("LOADED", ("arg", b[1], off))
    if t == "LOADED":
        r = b[1]
        if isinstance(r, tuple):
            return ("LOADED", r + (off,) if len(r) - 2 < MAX_PATH else "mixed")
        return b
    if t in ("CONST", "CONSTX", "GP", "GPX"):
        return ("LOADED", "glob")
    return ("LOADED", "other")


def add_kinds(a, b):
    if is_const(a) and is_const(b):
        return const(a[1] + b[1])
    if is_const(a):
        a, b = b, a
    # now `a` is not a constant
    if is_const(b):
        # an address plus a number (an argument or a typed number, the index): an indexed global (since
        # U15 gp is a constant address too; a pointer plus an address is no pointer)
        if a[0] in ("TY", "TYF", "ARG", "ARGX") and addr_like(b[1]):
            return ("CONSTX", b[1])
        # a plus a constant
        if a[0] in ("ARG", "ARGX", "GP", "GPX", "CONSTX", "LOADED", "RET", "SPX", "TY", "TYF"):
            return a
        if a[0] == "SPA":
            return ("SPA", a[1] + sgn(b[1]))
        return a if a[0] == "RA" else UNK
    # neither is a constant
    if STRICT and not (typed(a) and typed(b)):
        return fresh_of(a, b)
    if STRICT and not pointerish(a) and not pointerish(b):
        return TY
    if pointerish(a):
        return xver(a)
    if pointerish(b):
        return xver(b)
    return UNK


def sub_kinds(a, b):
    if is_const(a) and is_const(b):
        return const(a[1] - b[1])
    if is_const(b):
        if a[0] == "SPA":
            return ("SPA", a[1] - sgn(b[1]))
        return add_kinds(a, const(0))
    if STRICT:
        if not (typed(a) and typed(b)):
            return fresh_of(a, b)
        return xver(a) if pointerish(a) else TY
    if pointerish(a):
        return xver(a)
    return UNK


def fold(op, a, b):
    """Constant folding of the instructions that make constants."""
    if op in ("and", "andi"):
        return a & b
    if op in ("or", "ori"):
        return a | b
    if op in ("xor", "xori"):
        return a ^ b
    if op in ("sll", "slli"):
        return (a << (b & 31)) & M32
    if op in ("srl", "srli"):
        return a >> (b & 31)
    if op in ("sra", "srai"):
        s = a - (1 << 32) if a & 0x8000_0000 else a
        return (s >> (b & 31)) & M32
    if op in ("slt", "slti"):
        sa = a - (1 << 32) if a & 0x8000_0000 else a
        sb = b - (1 << 32) if b & 0x8000_0000 else b
        return int(sa < sb)
    if op in ("sltu", "sltiu"):
        return int(a < b)
    if op == "mul":
        return (a * b) & M32
    return None


# ---------------------------------------------------------------- one function

class Unit:
    """A function entry: the aliases at one address, analysed once."""

    def __init__(self, sym):
        self.sym = sym
        self.names = [sym.name]
        self.addr, self.size = sym.addr, sym.size
        self.insns = sym.insns
        self.xs = sym.xs
        self.statuses = [sym.status]
        self.rom = sym.rom
        self.uses_gp = False  # reads gp (the `.ann` needs `in gp: int(__global_pointer$)`, U15c)
        self.const_reads = []  # the pcs of the loads at a constant address (the window or a global)
        self.globals = set()  # the data objects its constant-address accesses touch (U15a)
        self.glob_indexed = []  # the pcs of the indexed accesses to them
        self.glob_bad = False  # an access at a constant address that no global variable can hold
        self.own = set()
        self.reasons = defaultdict(list)  # blocker -> a few (pc, text)
        self.calls = []  # (pc, target or None, kind)
        self.indirect_jumps = []
        self.tails = []
        self.mem = Counter()  # access class -> count
        self.noreturn = False
        self.noreturn_why = None
        self.dead_pcs = set()  # the points an entry constraint can rule out (n1, `dead_points`)
        self.own_stops = {}  # (U20b) stop address -> the pcs of its live calls and jumps (`CALL:stop`)
        self.stops = set()  # (U20c) the own stops and every callee's (`with_callee_stops`)
        self.own_loops = {}  # (U23d) loop head pc -> the MAY_LOOP families of the loops there (no blocker)
        self.partial = False  # (U23d) an own loop without a measure or a `partial` callee (`proved_may_loop`)
        self.no_exit = None  # (U23d) a live point from which no `ret`, tail call or stop is reachable ((v1))
        self.loops = False
        self.back_tails = []  # backward edges into a shared tail (U16, no blocker): their pcs
        self.frame_shape = "none"
        self.frame_size = 0
        self.addr_taken = False
        self.addr_escape = False
        self.screen = None
        self.screen_partial = None  # (U23d) the screen of a `partial` signature (U23c: loops may read)
        self.callee_units = []  # in-ELF direct callees (units), excluding noreturn ones
        self.nonstack = False  # touches memory other than its own stack and the window words it may
        self.io_reads = []  # the pcs of the `lw` of a window word at a constant address (U14b)
        self.io_bad = False  # an access at a constant address in the window that the model gets stuck at
        self.fields = set()  # the argument-rooted paths it uses as addresses: the word fields it needs (U18)
        self.field_pcs = []  # the accesses through them (no blocker since U18)
        self.loaded_reads = []  # the pcs of the loads through a loaded pointer (any root)
        self.has_call = False
        # (U22d) the lending model: the call and tail-call sites to callees of the world (pc, callee, tail), the
        # argument registers' kinds and sp at each, the arguments it uses as the base of a load or a store (its
        # own and, after `build`, through callees it passes them to), and whether it may keep a lent address
        self.sites = []
        self.site_args = {}
        self.base_ld, self.base_st = set(), set()
        self.keep_stores = []
        self.addr_stored = []
        self.keeps_own = None
        self.keeps = None
        self.cap_blocks = {}  # (U22d) a CALLEE:cap-* or FRAME:addr-escape blocker of a site -> the callees behind it

    @property
    def name(self):
        return self.names[0]

    def block(self, b, pc=None, text=""):
        self.own.add(b)
        if pc is not None and len(self.reasons[b]) < 3:
            self.reasons[b].append((pc, text))

    def spin(self, b, head, pc, text):
        """(U23d) A loop of a MAY_LOOP family with its head at `head`: the `.ann` of a `partial` function omits its
        `decreases`, so it is a mark, no blocker."""
        self.own_loops.setdefault(head, set()).add(b)
        if len(self.reasons[b]) < 3:
            self.reasons[b].append((pc, text))

    def partial_callees(self):
        return sorted({v.name for v in self.callee_units if v.partial})


def asm(i):
    if i.kind in ("ld",):
        return f"{i.op} x{i.rd}, {i.imm}(x{i.rs1})"
    if i.kind == "st":
        return f"{i.op} x{i.rs2}, {i.imm}(x{i.rs1})"
    return f"{i.op} rd={i.rd} rs1={i.rs1} rs2={i.rs2} imm={i.imm}"


def rule_ok(i):
    k, op = i.kind, i.op
    if k == "iop":
        return op in RULE_IOP
    if k == "sh":
        return op in RULE_SHIFT
    if k == "rop":
        return op in RULE_ROP
    if k == "jal":
        return i.rd in (0, 1)
    if k == "jalr":
        return (i.rd == 0 and i.rs1 == 1 and i.imm == 0) or i.rd == 1
    return True  # lui, auipc, ld, st, br


def is_ret(i):
    return i.kind == "jalr" and i.rd == 0 and i.rs1 == 1 and i.imm == 0


def name_noreturn(name):
    return name in NORETURN_NAMES


class World:
    def __init__(self, syms, rom, objs):
        self.syms = syms
        self.rom = rom
        self.objs = objs
        # what a `global SYM ro|rw` line can name (`rv32_elf::object`): data objects with a size
        self.data = sorted((a, n, name, w) for a, n, name, kind, w, _ in objs if kind == STT_OBJECT and n > 0)
        gps = [a for a, n, name, kind, w, _ in objs if name == GP_SYM]
        self.gp = gps[0] if len(gps) == 1 else None
        by_addr = {}
        for s in syms:
            if s.addr in by_addr:
                u = by_addr[s.addr]
                u.names.append(s.name)
                u.statuses.append(s.status)
                if len(s.insns) > len(u.insns):
                    u.insns, u.xs, u.size = s.insns, s.xs, s.size
            else:
                by_addr[s.addr] = Unit(s)
        for u in by_addr.values():
            # a name `--function` can select comes first
            order = sorted(range(len(u.names)), key=lambda k: u.statuses[k] != "ok")
            u.names = [u.names[k] for k in order]
            u.statuses = [u.statuses[k] for k in order]
        self.units = sorted(by_addr.values(), key=lambda u: u.addr)
        self.by_addr = by_addr
        self.noreturn_addrs = set()
        for u in self.units:
            if any(name_noreturn(n) for n in u.names):
                self.noreturn_addrs.add(u.addr)
                u.noreturn, u.noreturn_why = True, "name"
        self.stop_addrs = {}
        for name in STOP_NAMES:
            at = [u for u in self.units if not u.rom for nm in u.names if nm == name]
            if len(at) == 1:
                self.stop_addrs[at[0].addr] = name

    def rom_name(self, t):
        return self.rom.get(t)

    def find_unit(self, t):
        u = self.by_addr.get(t)
        if u is not None:
            return u, True
        # inside another unit?
        lo, hi = 0, len(self.units)
        while lo < hi:
            m = (lo + hi) // 2
            if self.units[m].addr <= t:
                lo = m + 1
            else:
                hi = m
        if lo and self.units[lo - 1].addr <= t < self.units[lo - 1].addr + max(self.units[lo - 1].size, 1):
            return self.units[lo - 1], False
        return None, False

    def object_at(self, a, w):
        """A data object that holds the `w` bytes from `a`, or None."""
        for oa, n, name, wr in self.data:
            if oa <= a and a + w <= oa + n:
                return oa, n, name, wr
            if oa > a:
                break
        return None

    def is_noreturn_target(self, t):
        if t in self.noreturn_addrs:
            return True
        n = self.rom.get(t)
        return n is not None and name_noreturn(n)


def analyse(world, u, noreturn_addrs):
    """The dataflow of one function. Fills the events; returns the CFG facts the noreturn test uses."""
    insns = u.insns
    n = len(insns)
    idx = {i.pc: k for k, i in enumerate(insns)}
    xpcs = {x[0] for x in u.xs}
    end = u.addr + u.size
    in_state = [None] * n
    ev = {"calls": [], "tails": [], "mem": [], "escapes": [], "ctrl": [], "frame": [], "rets": [], "jumpreg": [],
          "addr_taken": [], "sp_writes": [], "args": {}, "stvals": [], "joins": []}

    def target_idx(i):
        t = (i.pc + i.imm) & M32
        return idx.get(t), t

    def succ_of(k, i, st):
        """CFG successors of insn k (indices), independent of the state."""
        s = []
        if i.kind == "jal":
            if i.rd == 0:
                ti, t = target_idx(i)
                if ti is not None:
                    s.append(ti)
            else:
                s.append(k + 1)
        elif i.kind == "jalr":
            if i.rd != 0:
                s.append(k + 1)
        elif i.kind == "br":
            ti, t = target_idx(i)
            if ti is not None:
                s.append(ti)
            s.append(k + 1)
        else:
            s.append(k + 1)
        return [x for x in s if x < n]

    def init_state():
        regs = [UNK] * 32
        regs[ZERO] = const(0)
        regs[RA] = ("RA", None)
        regs[SP] = ("SPA", 0)
        # U15c: `in gp: int(__global_pointer$)` makes gp the constant (a fact of every point)
        regs[GP] = const(world.gp) if world.gp is not None else ("GP", None)
        for a in ARG_REGS:
            regs[a] = ("ARG", a - 10)
        return (tuple(regs), ())

    def join(a, b):
        ra = tuple(join_kind(x, y) for x, y in zip(a[0], b[0]))
        sa, sb = dict(a[1]), dict(b[1])
        sl = tuple(sorted((c, k) for c, k in sa.items() if sb.get(c) == k))
        return (ra, sl)

    def call_target(st, i):
        if i.kind == "jal":
            return (i.pc + i.imm) & M32
        k = st[0][i.rs1]
        if k[0] == "CONST":
            return (k[1] + i.imm) & ~1 & M32
        return None

    def noreturn_call(st, i):
        if i.kind not in ("jal", "jalr") or i.rd != 1:
            return False
        t = call_target(st, i)
        return t is not None and (t in noreturn_addrs or world.is_noreturn_target(t))

    def transfer(k, i, st, record):
        regs, slots = list(st[0]), dict(st[1])
        K = regs
        kind = i.kind

        def setr(rd, v):
            if rd:
                K[rd] = v
                if rd != SP and v[0] in ("SPA", "SPX") and record:
                    ev["addr_taken"].append(i.pc)

        if record and i.rd == SP and kind in ("lui", "auipc", "jal", "jalr", "ld", "iop", "sh", "rop", "csr"):
            ok = kind == "iop" and i.op == "addi" and i.rs1 == SP
            ev["sp_writes"].append((i.pc, ok))
        if kind == "lui":
            setr(i.rd, const(i.imm << 12))
        elif kind == "auipc":
            setr(i.rd, const(i.pc + (i.imm << 12)))
        elif kind == "iop":
            a = K[i.rs1]
            if i.op == "addi":
                setr(i.rd, add_kinds(a, const(i.imm)))
            elif STRICT:
                setr(i.rd, strict_iop(i, a))
            elif is_const(a):
                v = fold(i.op, a[1], i.imm & M32)
                setr(i.rd, const(v) if v is not None else UNK)
            elif i.op in ("andi", "ori", "xori") and pointerish(a):
                setr(i.rd, xver(a))
            else:
                setr(i.rd, UNK)
        elif kind == "sh":
            a = K[i.rs1]
            if STRICT:
                if i.op == "slli" and is_const(a):
                    setr(i.rd, const(a[1] << i.imm))
                elif i.op == "slli" and typed(a):
                    setr(i.rd, TY)
                else:
                    setr(i.rd, UNK)
            elif is_const(a):
                v = fold(i.op, a[1], i.imm)
                setr(i.rd, const(v) if v is not None else UNK)
            else:
                setr(i.rd, UNK)
        elif kind == "rop":
            a, b = K[i.rs1], K[i.rs2]
            if i.op == "add":
                setr(i.rd, add_kinds(a, b))
            elif i.op == "sub":
                setr(i.rd, sub_kinds(a, b))
            elif STRICT:
                setr(i.rd, strict_rop(i, a, b))
            elif is_const(a) and is_const(b):
                v = fold(i.op, a[1], b[1])
                setr(i.rd, const(v) if v is not None else UNK)
            elif i.op in ("and", "or", "xor") and (pointerish(a) or pointerish(b)):
                setr(i.rd, xver(a if pointerish(a) else b))
            else:
                setr(i.rd, UNK)
        elif kind == "ld":
            b = K[i.rs1]
            v = UNK
            if i.op == "lw":
                v = loaded_from(b, i.imm)
                if i.rs1 == SP and b[0] == "SPA":
                    c = b[1] + i.imm
                    v = dict(slots).get(c, v)
            setr(i.rd, v)
        elif kind == "st":
            b = K[i.rs1]
            w = {"sb": 1, "sh": 2, "sw": 4}[i.op]
            if b[0] == "SPA":
                c = b[1] + i.imm
                for s in [s for s in slots if s < c + w and c < s + 4]:
                    del slots[s]
                if w == 4:
                    slots[c] = K[i.rs2]
        elif kind == "csr":
            # `.write rd .any` (U19b, U19c): a fresh word each time, related to nothing
            setr(i.rd, CSR_KIND)
        elif kind in ("jal", "jalr"):
            if i.rd == 1:
                for r in TEMP_REGS + list(ARG_REGS) + [RA]:
                    K[r] = UNK
                K[10] = RETV
                K[11] = RETV
            elif i.rd:
                K[i.rd] = UNK
        # the sp bookkeeping: raising sp drops the slots now below it
        if K[SP][0] == "SPA":
            lowc = K[SP][1]
            slots = {c: v for c, v in slots.items() if c >= lowc}
        st2 = (tuple(K), tuple(sorted(slots.items())))
        return st2

    # --- the fixpoint
    in_state[0] = init_state() if n else None
    work = [0] if n else []
    iters = 0
    while work:
        k = work.pop()
        iters += 1
        if iters > 200_000:
            break
        i = insns[k]
        st = in_state[k]
        out = transfer(k, i, st, False)
        ss = succ_of(k, i, st)
        # a call to a noreturn function does not fall through
        if noreturn_call(st, i):
            ss = []
        for s in ss:
            if in_state[s] is None:
                in_state[s] = out
                work.append(s)
            else:
                j = join(in_state[s], out)
                if j != in_state[s]:
                    in_state[s] = j
                    work.append(s)
    dead = dead_points(world, u, insns, in_state, succ_of, noreturn_call, idx, noreturn_addrs)
    u.dead_pcs = {insns[k].pc for k in dead}
    # (U22d) the kept registers (s0 to s11) that the live edges into a forward join disagree on: the checker
    # makes them any word there, and a `join` cannot type them (`infer.rs`, the design's question 9). A loop
    # head is LOOP:kept's
    into = defaultdict(list)
    for k, i in enumerate(insns):
        if in_state[k] is None or k in dead:
            continue
        ss = [] if noreturn_call(in_state[k], i) else succ_of(k, i, in_state[k])
        if ss:
            out = transfer(k, i, in_state[k], False)
            for x in ss:
                if x not in dead:
                    into[x].append((k, out[0]))
    ev["joins"] = []
    for x, es in into.items():
        if len(es) < 2:
            continue
        if any(k >= x for k, _ in es):
            seen, todo = set(), [x]
            while todo:
                y = todo.pop()
                if y not in seen and in_state[y] is not None:
                    seen.add(y)
                    todo += succ_of(y, insns[y], in_state[y])
            if any(k >= x and k in seen for k, _ in es):
                continue  # a loop head
        for r in S_REGS:
            ks = {regs[r] for _, regs in es}
            if len(ks) > 1 and all(typed(k) for k in ks):  # a word with no type on some edge has none anyway
                ev["joins"].append((x, r))
    # --- the events, from the final states
    for k, i in enumerate(insns):
        st = in_state[k]
        if st is None or k in dead:
            continue  # unreachable instruction, or one the entry constraint can rule out (n1)
        regs = st[0]
        sp_k = regs[SP]
        transfer(k, i, st, True)
        if i.kind in ("ld", "st"):
            b = regs[i.rs1]
            w = {"lb": 1, "lbu": 1, "lh": 2, "lhu": 2, "lw": 4, "sb": 1, "sh": 2, "sw": 4}[i.op]
            ev["mem"].append((i.pc, i.kind, w, i.imm, i.rs1, b, sp_k))
            if i.kind == "st" and regs[i.rs2][0] in ("SPA", "SPX") and i.rs2 != SP:
                ev["escapes"].append((i.pc, "stored"))
            if i.kind == "st":
                ev["stvals"].append((i.pc, b, regs[i.rs2]))
        if i.kind in ("jal", "jalr") and i.rd == 1:
            t = call_target(st, i)
            ev["calls"].append((i.pc, t, [r for r in ARG_REGS if regs[r][0] in ("SPA", "SPX")]))
            ev["args"][i.pc] = (tuple(regs[r] for r in ARG_REGS), sp_k)
        elif i.kind == "jal" and i.rd == 0:
            t = (i.pc + i.imm) & M32
            if not (u.addr <= t < end and t in idx):
                ev["tails"].append((i.pc, t, [r for r in ARG_REGS if regs[r][0] in ("SPA", "SPX")], sp_k))
                ev["args"][i.pc] = (tuple(regs[r] for r in ARG_REGS), sp_k)
        elif i.kind == "jalr" and i.rd == 0:
            if is_ret(i):
                ev["rets"].append((i.pc, sp_k))
            else:
                kk = regs[i.rs1]
                if kk[0] == "CONST":
                    t = (kk[1] + i.imm) & ~1 & M32
                    if u.addr <= t < end:
                        ev["jumpreg"].append(i.pc)
                    else:
                        ev["tails"].append((i.pc, t, [r for r in ARG_REGS if regs[r][0] in ("SPA", "SPX")], sp_k))
                        ev["args"][i.pc] = (tuple(regs[r] for r in ARG_REGS), sp_k)
                else:
                    ev["jumpreg"].append(i.pc)
        elif i.kind == "br":
            ti, t = target_idx(i)
            if ti is None and ((i.pc + i.imm) & M32) not in xpcs:
                ev["ctrl"].append((i.pc, "branch leaves the symbol or hits no instruction boundary"))
        # fall off the end
        if k == n - 1 and (i.kind not in ("jal", "jalr") or i.rd != 0) and i.kind != "br":
            if not noreturn_call(st, i):
                ev["ctrl"].append((i.pc, "control falls off the end of the symbol"))
        if k == n - 1 and i.kind == "br":
            ev["ctrl"].append((i.pc, "the last instruction is a branch: the fall-through leaves the symbol"))
    # --- may a `ret` or an unknown exit be reached? (for the noreturn test and the screen)
    reach = [False] * n
    stack = [0] if n else []
    while stack:
        k = stack.pop()
        if reach[k]:
            continue
        reach[k] = True
        st = in_state[k] if in_state[k] is not None else init_state()
        i = insns[k]
        ss = succ_of(k, i, st)
        if noreturn_call(st, i):
            ss = []
        stack.extend(ss)
    exits = []
    for k, i in enumerate(insns):
        if not reach[k]:
            continue
        st = in_state[k] if in_state[k] is not None else init_state()
        if is_ret(i):
            exits.append(k)
        elif i.kind == "jalr" and i.rd == 0:
            exits.append(k)  # a jump out through a register or a tail call: it may return
        elif i.kind == "jal" and i.rd == 0:
            t = (i.pc + i.imm) & M32
            if not (t in idx):
                if not (t in noreturn_addrs or world.is_noreturn_target(t)):
                    exits.append(k)
        elif i.kind == "br" and ((i.pc + i.imm) & M32) not in idx:
            exits.append(k)
    u.may_return = bool(exits) or bool(u.xs)
    u.cfg = (succ_of, in_state, reach, noreturn_call, idx)
    return ev, in_state, reach


FACT_KINDS = ("ARG", "ARGX", "CONST", "TY")
# The branches whose arms carry facts (`brFacts`): `beq` and `bne`, and since U13 the comparisons
# (`a < b` and `b ≤ a` of the words read unsigned or signed). `--n1-branches eq` leaves the
# comparisons out (the checker before U13).
FACT_BRANCHES = {"beq", "bne", "blt", "bge", "bltu", "bgeu"}


def dead_points(world, u, insns, in_state, succ_of, noreturn_call, idx, noreturn_addrs):
    """The points the checker can treat as dead under some entry constraint (unit U11, n1).

    The checker accepts a point whose facts contradict each other without checking it. The facts that
    can contradict an entry constraint come from `beq`/`bne` and the comparisons (U13) between
    registers whose types the entry determines (`brFacts`): arguments, linear forms of them,
    constants, and annotated scalars. So the model takes the points that cannot reach an exit (a
    `ret`, a jump out, ...: they end in a call to a noreturn function) and keeps those that every way
    in reaches through an arm of such a branch. A doomed point that some other edge reaches (a
    fall-through, a branch on a loaded or returned value) stays live. A comparison's fact holds only
    when the `.ann` puts the operands in the window (`0 ≤ x < 2^32` unsigned, `-2^31 ≤ x < 2^31`
    signed), which the model does not see. An upper bound: the facts must also contradict an entry
    constraint that the callers meet, and the `.ann` must say it."""
    n = len(insns)
    reached = [st is not None for st in in_state]

    def succs(k):
        return succ_of(k, insns[k], in_state[k]) if not noreturn_call(in_state[k], insns[k]) else []

    def is_exit(k):
        i = insns[k]
        if i.kind == "jalr" and i.rd == 0:
            return True  # `ret`, or a jump out through a register
        if i.kind == "jal" and i.rd == 0:
            t = (i.pc + i.imm) & M32
            return t not in idx and not (t in noreturn_addrs or world.is_noreturn_target(t))
        if i.kind == "br" and ((i.pc + i.imm) & M32) not in idx:
            return True
        # falling off the end, unless the last instruction is a noreturn call
        return k == n - 1 and not noreturn_call(in_state[k], i) and not (i.kind == "jal" and i.rd == 0)

    can_exit = [False] * n
    changed = True
    while changed:
        changed = False
        for k in range(n - 1, -1, -1):
            if reached[k] and not can_exit[k] and (is_exit(k) or any(can_exit[j] for j in succs(k))):
                can_exit[k] = True
                changed = True
    doomed = {k for k in range(n) if reached[k] and not can_exit[k]}
    if not doomed or 0 in doomed:
        return set()  # nothing to rule out, or the function never returns (no entry constraint can help)

    def factful(j, k):
        i = insns[j]
        if i.kind != "br" or i.op not in FACT_BRANCHES:
            return False
        regs = in_state[j][0]
        return all(regs[r][0] in FACT_KINDS for r in (i.rs1, i.rs2))

    # the doomed points some other edge reaches stay live, and so does what they reach
    live = []
    for j in range(n):
        if reached[j] and j not in doomed:
            live += [k for k in succs(j) if k in doomed and not factful(j, k)]
    keep = set()
    while live:
        k = live.pop()
        if k not in keep:
            keep.add(k)
            live += [x for x in succs(k) if x in doomed]
    return doomed - keep


def classify(world, u, noreturn_addrs):
    """Fill `u` from the dataflow. Returns nothing; u.own holds the blockers."""
    u.own = set()
    u.reasons = defaultdict(list)
    u.calls, u.tails, u.mem = [], [], Counter()
    u.callee_units = []
    u.own_stops = {}
    u.own_loops = {}
    u.nonstack = False
    u.io_reads, u.io_bad = [], False
    u.fields, u.field_pcs, u.loaded_reads = set(), [], []
    u.uses_gp, u.const_reads = False, []
    u.globals, u.glob_indexed, u.glob_bad = set(), [], False
    u.addr_taken = u.addr_escape = False
    u.has_call = False
    u.sites, u.site_args, u.base_ld, u.base_st, u.keep_stores, u.keeps_own = [], {}, set(), set(), [], None
    # selection
    good = [s for s in u.statuses if s == "ok"]
    if not good:
        st = u.statuses[0]
        if "size 0" in st:
            u.block("SELECT:size0")
        elif "function symbols are named" in st:
            u.block("SELECT:duplicate-name")
        else:
            u.block("SELECT:other")
    # profile
    for pc, ln, lo, hi in u.xs:
        b = classify_x(lo, hi)
        u.block(b, pc, f"{lo} {hi}")
    if not u.insns:
        return
    ev, in_state, reach = analyse(world, u, noreturn_addrs)
    u.site_args = ev["args"]
    insns = u.insns
    # the rule table (a `lui` or `auipc` of a peripheral constant is no blocker: the checker types it as a
    # constant, and refuses only an access it cannot place, below)
    for i in insns:
        if i.pc in u.dead_pcs:
            continue
        if not rule_ok(i):
            if i.kind == "jalr" and i.rd == 0:
                continue  # JUMP, below
            if i.kind == "jal":
                u.block("RULE:jal-link", i.pc, f"jal x{i.rd}")
            else:
                u.block("RULE:" + i.op, i.pc, asm(i))
    # gp: read (the `.ann` says its value, U15c), never written (`[gp]`)
    for k, i in enumerate(insns):
        if i.pc in u.dead_pcs or in_state[k] is None:
            continue
        if GP in (i.rs1, i.rs2):
            u.uses_gp = True
        if i.rd == GP and i.kind in ("lui", "auipc", "iop", "sh", "rop", "ld", "csr"):
            u.block("GP:write", i.pc, asm(i))
    # control
    for pc, why in ev["ctrl"]:
        u.block("CTRL:out", pc, why)
    u.indirect_jumps = ev["jumpreg"]
    for pc in u.indirect_jumps:
        u.block("JUMP:reg", pc)
    if any(i.pc + i.imm <= i.pc for i in insns if i.kind in ("br",) or (i.kind == "jal" and i.rd == 0)):
        u.loops = True
    # a backward branch or jump whose target cannot reach it (a shared tail laid out before the jump) is no
    # loop: the target's reachable points are a tail (U16, `Fn.tails`, what `infer.rs` computes over the
    # same successors), and the edge needs no measure. No blocker; counted
    succ_of = u.cfg[0]
    for k, i in enumerate(insns):
        if i.pc in u.dead_pcs or in_state[k] is None:
            continue
        if not (i.kind == "br" or (i.kind == "jal" and i.rd == 0)) or i.pc + i.imm > i.pc:
            continue
        t = next((j for j, x in enumerate(insns) if x.pc == (i.pc + i.imm) & M32), None)
        if t is None:
            continue
        seen, todo = set(), [t]
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            if x != k:
                todo += succ_of(x, insns[x], in_state[x])
        if k not in seen:
            u.back_tails.append(i.pc)
    # calls
    for pc, t, spargs in ev["calls"]:
        u.has_call = True
        entry = {"pc": pc, "target": t}
        if t is None:
            u.block("CALL:reg", pc)
            entry["kind"] = "reg"
        else:
            cu, exact = world.find_unit(t)
            if cu is u:
                u.block("CALL:recursive", pc, f"{t:#x}")
                entry["kind"] = "self"
            elif cu is not None and exact:
                # a function of the ELF, or with `--rom` of the ROM image (an entry or a function)
                entry["kind"] = "rom-fn" if cu.rom else "direct"
                entry["name"] = cu.name
                if t in world.stop_addrs:
                    u.own_stops.setdefault(t, []).append(pc)  # U20b: the path ends at the stop
                elif cu.addr in noreturn_addrs or world.is_noreturn_target(t):
                    u.block("CALL:noreturn", pc, cu.name)
                else:
                    u.callee_units.append(cu)
                    u.sites.append((pc, cu, False))
            elif rng(t, ROM):
                u.block("CALL:rom", pc, f"{t:#x} {world.rom_name(t)}")
                entry["kind"] = "rom"
                entry["name"] = world.rom_name(t)
                if world.is_noreturn_target(t):
                    u.block("CALL:noreturn", pc, f"{world.rom_name(t)}")
            else:
                u.block("CALL:unknown", pc, f"{t:#x}")
                entry["kind"] = "unknown"
        if spargs:
            u.addr_escape = True
            # (U22d) to a callee of the world `lend` decides whether it borrows the address; one the model does
            # not see might
            if entry["kind"] in ("reg", "self", "rom", "unknown"):
                u.block("FRAME:addr-escape", pc, "stack address in " + ",".join(f"a{r - 10}" for r in spargs)
                        + " to a callee the model does not see")
        u.calls.append(entry)
    for pc, t, spargs, _ in ev["tails"]:
        entry = {"pc": pc, "target": t}
        cu, exact = world.find_unit(t)
        if cu is not None and exact and cu is not u:
            # U12: checked as a tail call (`Fn.tailOk`), its target a callee of the set (with `--rom`, a
            # ROM entry or function too)
            entry["kind"] = "rom-fn" if cu.rom else "direct"
            entry["name"] = cu.name
            if t in world.stop_addrs:
                u.own_stops.setdefault(t, []).append(pc)  # U20b: a jump to a stop (`stopOk`, rd = x0)
            elif cu.addr in noreturn_addrs or world.is_noreturn_target(t):
                u.block("CALL:noreturn", pc, cu.name)
            else:
                u.callee_units.append(cu)
                u.sites.append((pc, cu, True))
        elif rng(t, ROM):
            u.block("TAIL:rom", pc, f"{t:#x} {world.rom_name(t)}")
            entry["kind"] = "rom"
        else:
            u.block("TAIL:unknown", pc, f"{t:#x}")
            entry["kind"] = "unknown"
        if spargs:
            u.addr_escape = True
            if entry["kind"] in ("rom", "unknown"):
                u.block("FRAME:addr-escape", pc, "stack address in a tail call to a callee the model does not see")
        u.tails.append(entry)
    # (U22d) a stack address stored to memory is no blocker: a store checks its address, not the word it writes
    # (the U22 design's "現状"; not run: no proved function stores one)
    u.addr_stored = [pc for pc, how in ev["escapes"]]
    u.addr_escape |= bool(u.addr_stored)
    u.addr_taken = bool(ev["addr_taken"])
    # (U22d) the stores outside its own stack of a pointer it may borrow: `lend` decides whether it keeps one
    u.keep_stores = [(pc, v) for pc, b, v in ev["stvals"] if b[0] not in ("SPA", "SPX")
                     and (v[0] in ("ARG", "ARGX") or (v[0] == "LOADED" and isinstance(v[1], tuple)))]
    # frame
    sp_bad = False
    for pc, ok in ev["sp_writes"]:
        if not ok:
            u.block("FRAME:variable", pc)
            sp_bad = True
    min_c = 0
    for pc, kd, w, off, base, b, spk in ev["mem"]:
        t = b[0]
        if base == SP:
            if t != "SPA":
                u.block("FRAME:inconsistent", pc, "sp is not a known offset from the entry sp")
                sp_bad = True
                continue
            c = b[1] + off
            if c + w > 0:
                u.block("FRAME:inconsistent", pc, f"access at entry sp{c:+d}: the caller's frame")
                sp_bad = True
            elif c < b[1]:
                u.block("FRAME:inconsistent", pc, f"access below the current sp (entry sp{c:+d}, sp = entry sp{b[1]:+d})")
                sp_bad = True
            elif c % w:
                u.block("FRAME:inconsistent", pc, "misaligned stack access")
                sp_bad = True
            min_c = min(min_c, c)
            u.mem["stack_slot"] += 1
            continue
        if t == "ARG":
            u.mem["arg_const"] += 1
            u.nonstack = True
            (u.base_ld if kd == "ld" else u.base_st).add(b[1])
        elif t == "ARGX":
            u.mem["arg_indexed"] += 1
            u.nonstack = True
            (u.base_ld if kd == "ld" else u.base_st).add(b[1])
        elif t == "SPA":
            u.mem["stack_addr"] += 1
            min_c = min(min_c, b[1] + off)
        elif t == "SPX":
            u.mem["stack_indexed"] += 1
        elif t in ("GP", "GPX"):
            u.mem["gp"] += 1
            u.nonstack = True
            u.block("GLOBAL:gp", pc)
        elif t in ("CONST", "CONSTX"):
            v = b[1]
            cls = addr_class(v) if addr_like(v) else "other"
            u.mem["global_" + cls] += 1
            ea = (v + off) & M32
            word = t == "CONST" and w == 4 and ea % 4 == 0 and PERIPH[0] <= ea and ea + 4 <= PERIPH[1]
            if t == "CONST" and kd == "ld":
                u.const_reads.append(pc)
            if cls == "periph":
                # a word of the window the model has a step for needs no capability (U14b, U14c)
                if not (word and (kd == "ld" or deny_of(ea) is None)):
                    u.nonstack = True
                if kd == "ld" and word:
                    u.mem["periph_load"] += 1  # U14b: `ioLoadOk`
                    u.io_reads.append(pc)
                elif kd == "ld":
                    u.block("PERIPH:load", pc, f"{w}-byte load at {ea:#x}" + (" + index" if t == "CONSTX" else ""))
                    u.io_bad |= t == "CONST"
                elif word:
                    deny = deny_of(ea)
                    if deny is None:
                        u.mem["periph_store"] += 1  # U14c: `ioStoreOk`
                    else:
                        u.block(deny[0], pc, f"4-byte store at {ea:#x} ({deny[1]})")
                        u.io_bad = True
                else:
                    u.block("PERIPH:store", pc, f"{w}-byte store at {ea:#x}" + (" + index" if t == "CONSTX" else ""))
                    u.io_bad |= t == "CONST"
            else:
                # U15a: a `global` line covers an access that a data object holds (an indexed one at the
                # object of its base; the `.ann` bounds the index)
                obj = world.object_at(ea, w if t == "CONST" else 1)
                if obj is None:
                    u.block("GLOBAL:outside", pc, f"{w}-byte {'load' if kd == 'ld' else 'store'} at {ea:#x} ({cls})"
                            + (" + index" if t == "CONSTX" else ""))
                    u.nonstack = True
                    u.glob_bad |= t == "CONST"
                elif kd == "st" and not obj[3]:
                    u.block("GLOBAL:ro-store", pc, f"{obj[2]} ({obj[0]:#x})")
                    u.nonstack = True
                    u.glob_bad |= t == "CONST"
                elif t == "CONST" and ea % w:
                    u.block("GLOBAL:misaligned", pc, f"{w}-byte access at {ea:#x}")
                    u.nonstack = True
                    u.glob_bad = True
                else:
                    u.globals.add(obj[2])
                    if t == "CONSTX":
                        u.glob_indexed.append(pc)
        elif t == "LOADED":
            u.mem["loaded_ptr"] += 1
            u.nonstack = True
            r = b[1]
            if kd == "ld":
                u.loaded_reads.append(pc)
            if isinstance(r, tuple):
                # U18: a frozen word field of an argument's borrow types the pointer (`fieldTy`); checked below
                u.fields.add(r)
                u.field_pcs.append(pc)
            elif r == "glob":
                u.block("MEM:loaded-ptr-global", pc, "a pointer read at a constant address (a global: no fields, (d))")
            else:
                u.block("MEM:loaded-ptr-other", pc, f"a pointer read from memory, root {r}")
        elif t in ("TY", "TYF"):
            u.mem["unknown_base"] += 1
            u.nonstack = True
            u.block("MEM:unknown-base", pc, "a computed number used as an address")
        elif t == "RET":
            u.mem["returned_ptr"] += 1
            u.nonstack = True
            u.block("MEM:returned-ptr", pc, "a pointer a callee returned")
        else:
            u.mem["unknown_base"] += 1
            u.nonstack = True
            u.block("MEM:unknown-base", pc, t)
    # U18 (a1): a field is frozen, so no store may touch its word (`storeOk`); a container is the root path of
    # the base (`ARG i` is `("arg", i)`), a field the word at `p[-1]` of the container `p[:-1]`. Writing a
    # field needs fields that change ((a2), deferred). A function whose signature has fields makes no live
    # call or tail call (`fieldless`)
    for pc, kd, w, off, base, b, spk in ev["mem"]:
        if kd != "st" or base == SP:
            continue
        box = ("arg", b[1]) if b[0] == "ARG" else b[1] if b[0] == "LOADED" and isinstance(b[1], tuple) else None
        hit = [p for p in u.fields if p[:-1] == box and off < p[-1] + 4 and p[-1] < off + w]
        if hit:
            u.block("MEM:loaded-ptr-store", pc, f"a {w}-byte store into the field at +{hit[0][-1]:#x} of a{box[1]}"
                    + "".join(f"->+{x:#x}" for x in box[2:]))
    # (U22d) a function with word fields may call since U22b (`fieldless` is gone): a range it lends read-write
    # must miss its field words (`missesFields`), which the model does not see
    # GLOBAL:value: an indexed access to a global inside a loop (a backward branch or jump and its target)
    # that a branch comparing a word read from memory with an index (a loop counter, an indexed address)
    # closes or leaves:
    # the bound is the value of a global, which the checker does not know (`fix_cache_generation_overflow`)
    if u.glob_indexed:
        idx = {i.pc: k for k, i in enumerate(insns)}
        loops = [(idx[(i.pc + i.imm) & M32], k) for k, i in enumerate(insns)
                 if in_state[k] is not None and i.pc not in u.dead_pcs
                 and (i.kind == "br" or (i.kind == "jal" and i.rd == 0))
                 and ((i.pc + i.imm) & M32) in idx and idx[(i.pc + i.imm) & M32] <= k]

        def by_value(j):
            i = insns[j]
            if i.kind != "br" or in_state[j] is None:
                return False
            ks = [in_state[j][0][r] for r in (i.rs1, i.rs2)]
            # a word read from memory against an index (a loop counter or an indexed address)
            return any(x[0] in ("LOADED", "RET") for x in ks) and any(x[0] in ("TY", "CONSTX", "ARGX") for x in ks)
        for pc in u.glob_indexed:
            m = idx[pc]
            if any(t <= m <= k and any(by_value(j) for j in range(t, k + 1)) for t, k in loops):
                u.block("GLOBAL:value", pc, "an indexed global in a loop bounded by a value read from memory")
    # LOOP:poll (U17d): a loop all of whose branches compare only words read at a constant address in the
    # same pass (the peripheral window or a global, `const_reads`), through masks and shifts by constants, and
    # that calls nothing:
    # a wait for a status bit or a flag. Every such read is an arbitrary word in the model (U14b, U15 (h1)),
    # so nothing the loop changes can be a measure (`decreases`), and the checker refuses the back edge
    # (`[rank]`; `rtc_clk_cpu_freq_to_xtal`, U17b). A backward edge into a shared tail is no loop (U16)
    # LOOP:poll-loaded (U18d): the same wait through a pointer read from memory that the loop does not
    # change (`spi_flash_hal_poll_cmd_done` waits for a bit of `host->spi`, a field's window block)
    reads = set(u.const_reads)
    lreads = set(u.loaded_reads)
    idx = {i.pc: k for k, i in enumerate(insns)}
    writes = ("lui", "auipc", "iop", "sh", "rop", "ld", "csr")
    via = set()

    def polled(r, j, t, kept):
        """The value of `r` before instruction `j` comes from a read at a constant address, or through a
        loaded pointer in a register of `kept` (one the loop does not write), made at or after `t`, through
        instructions with constant other operands."""
        if r == ZERO:
            return True
        for m in range(j - 1, t - 1, -1):
            d = insns[m]
            if d.kind in writes and d.rd == r:
                if d.kind == "ld":
                    if d.pc in lreads and d.rs1 in kept:
                        via.add(d.pc)
                        return True
                    return d.pc in reads
                if d.kind in ("iop", "sh"):
                    return polled(d.rs1, m, t, kept)
                if d.kind == "rop" and in_state[m] is not None:
                    ks = [(x, in_state[m][0][x]) for x in (d.rs1, d.rs2)]
                    var = [x for x, k in ks if not is_const(k)]
                    return bool(var) and all(polled(x, m, t, kept) for x in var)
                return False
        return False

    def compares_polled(j, t, kept):
        """The branch `j` compares polled words with constants: an operand that is a constant at the branch
        (`li a3, 1` before the loop head, which the loop does not write) needs no read in the pass (U21d)."""
        if in_state[j] is None:
            return False
        var = [x for x in (insns[j].rs1, insns[j].rs2) if not is_const(in_state[j][0][x])]
        return bool(var) and all(polled(x, j, t, kept) for x in var)
    for k, i in enumerate(insns):
        if i.pc in u.dead_pcs or in_state[k] is None or i.pc in u.back_tails:
            continue
        if not (i.kind == "br" or (i.kind == "jal" and i.rd == 0)):
            continue
        t = idx.get((i.pc + i.imm) & M32)
        if t is None or t > k:
            continue
        body = range(t, k + 1)
        if any(insns[j].kind in ("jal", "jalr") and insns[j].rd == RA for j in body):
            continue  # a call in the body: not the simple wait this models (often a jump back to an assert)
        brs = [j for j in body if insns[j].kind == "br" and insns[j].pc not in u.dead_pcs]
        kept = set(range(32)) - {insns[j].rd for j in body if insns[j].kind in writes}
        via.clear()
        if brs and all(compares_polled(j, t, kept) for j in brs):
            if via:
                u.spin("LOOP:poll-loaded", insns[t].pc, i.pc, f"a loop from {insns[t].pc:#x} that waits for a word read "
                       "through a loaded pointer")
            else:
                u.spin("LOOP:poll", insns[t].pc, i.pc, f"a loop from {insns[t].pc:#x} that waits for a word read at a "
                       "constant address")
    # LOOP:list (U18d): a loop that carries a pointer round and reads it through itself (`lw r, k(r)`,
    # `p = p->next`), and branches on it or on a word read through it (a test for NULL, or for an item,
    # `vListInsert`): its length is a property of memory, which no measure of the checker (a Presburger
    # term of the point's variables) describes. The pointer at the chase is a loaded word, or unknown (an
    # argument met a loaded word at the loop head). The loop is what the back edge's target reaches and what
    # reaches the back edge (a loop entered in its middle, `vListInsert`, keeps its entry out)
    live = [in_state[j] is not None and insns[j].pc not in u.dead_pcs for j in range(len(insns))]
    preds = defaultdict(list)
    for j in range(len(insns)):
        if live[j]:
            for x in succ_of(j, insns[j], in_state[j]):
                preds[x].append(j)
    # (U23d) the (v1) screen of a `partial` function (`exits_ok`, U23b): from every live point a `ret`, a tail call
    # or a stop is reachable, unless the signature says `ensures false`. `no_exit` is the first point without one
    ends = {pc for pc, *_ in ev["tails"]} | {pc for pcs in u.own_stops.values() for pc in pcs}
    reach_end, todo = set(), [k for k, i in enumerate(insns) if live[k] and (is_ret(i) or i.pc in ends)]
    while todo:
        x = todo.pop()
        if x not in reach_end:
            reach_end.add(x)
            todo += [p for p in preds[x] if insns[p].pc not in ends]
    u.no_exit = next((insns[k].pc for k in range(len(insns)) if live[k] and k not in reach_end), None)

    def chases(j):
        d = insns[j]
        return d.op == "lw" and d.rd == d.rs1 and d.rd != ZERO

    def through(x, j, t, chase):
        """The value of `x` before `j` is a carried pointer of `chase`, or read through one, in this pass."""
        for m in range(j - 1, t - 1, -1):
            d = insns[m]
            if d.kind in writes and d.rd == x:
                if d.kind == "ld":
                    return d.rs1 in chase or through(d.rs1, m, t, chase)
                if d.kind in ("iop", "sh"):
                    return through(d.rs1, m, t, chase)
                return False
        return x in chase

    for k, i in enumerate(insns):
        if not live[k] or i.pc in u.back_tails or not (i.kind == "br" or (i.kind == "jal" and i.rd == 0)):
            continue
        t = idx.get((i.pc + i.imm) & M32)
        if t is None or t > k:
            continue
        back, todo = {t}, [k]
        while todo:
            x = todo.pop()
            if x not in back:
                back.add(x)
                todo += preds[x]
        body, todo = set(), [t]
        while todo:
            x = todo.pop()
            if x in back and x not in body:
                body.add(x)
                todo += succ_of(x, insns[x], in_state[x])
        # carried: in the loop only chases write it (`lw a5, 4(a0); lw a5, 0(a5)` each pass reads a field of a
        # field, no list)
        chase = {insns[j].rd for j in body if chases(j) and in_state[j][0][insns[j].rd][0] in ("LOADED", "UNK")}
        chase = {r for r in chase if not any(insns[m].kind in writes and insns[m].rd == r and not chases(m) for m in body)}
        if chase and any(insns[j].kind == "br" and (through(insns[j].rs1, j, t, chase) or through(insns[j].rs2, j, t, chase))
                         for j in sorted(body) if j >= t):
            r = min(chase)
            u.spin("LOOP:list", insns[t].pc, i.pc, f"a loop from {insns[t].pc:#x} that walks a list (x{r} = *(x{r} + k))")
    # LOOP:kept (U21d): a loop that writes a kept register (s0 to s11) and needs the value it had at the loop
    # head: a branch that leaves the loop compares it, or a load or store uses it as its base, directly or
    # through `addi`, shifts and register operations in the pass. `inv` cannot type a kept register, and the
    # registers a loop writes are any word at its head (`infer.rs`, `writes`: the natural loop, the points
    # between the head and its last backward edge that reach a backward edge to the head), so the counter
    # has no bound and no measure (`[edge]`, `[rank]`: `mmu_hal_paddr_to_vaddr`) and the pointer no range
    # (`[store]`: `__ultoa_invert`). A loop with a call keeps its counter in one. Only a register the loop steps
    # counts (`steps`)

    def from_head(x, j, t, kept):
        """The value of `x` before `j` derives from a register of `kept` as it was at the loop head `t`."""
        for m in range(j - 1, t - 1, -1):
            d = insns[m]
            if d.kind in writes and d.rd == x:
                if d.kind in ("iop", "sh"):
                    return from_head(d.rs1, m, t, kept)
                if d.kind == "rop":
                    return from_head(d.rs1, m, t, kept) or from_head(d.rs2, m, t, kept)
                return False
        return x in kept

    def steps(d, r):
        """`d` adds to `r` (`addi s0, s0, 1`, `add s3, s3, a5`): a counter or a pointer the loop steps, what a linear
        measure or a range would have to type. A heuristic: a kept register the loop shifts (`srli s2, s2, 4`) or
        sets again on each pass (`li s0, 0x68`) does not count, and a stepped one in an exit test counts even when
        another register carries the measure"""
        return d.rd == r and (d.op == "addi" and d.rs1 == r or d.op in ("add", "sub") and d.rs1 == r
                              or d.op == "add" and d.rs2 == r)
    last_of = {}
    for k, i in enumerate(insns):
        t = idx.get((i.pc + i.imm) & M32)
        if (live[k] and i.pc not in u.back_tails and (i.kind == "br" or (i.kind == "jal" and i.rd == 0))
                and t is not None and t <= k):
            last_of[t] = max(last_of.get(t, k), k)
    for t, last in sorted(last_of.items()):
        body = set()
        for j in range(last, t - 1, -1):
            ss = succ_of(j, insns[j], in_state[j]) if live[j] else []
            if t in ss or any(x > j and x in body for x in ss):
                body.add(j)
        written = {insns[j].rd for j in body if insns[j].kind in writes and insns[j].rd in S_REGS}
        kept = {r for r in written
                if all(steps(insns[j], r) for j in body if insns[j].kind in writes and insns[j].rd == r)}
        for j in sorted(body):
            d = insns[j]
            if d.kind == "br" and any(x not in body for x in succ_of(j, d, in_state[j])):
                uses = [x for x in (d.rs1, d.rs2) if from_head(x, j, t, kept)]
            elif d.kind in ("ld", "st"):
                uses = [d.rs1] if from_head(d.rs1, j, t, kept) else []
            else:
                continue
            if uses:
                u.block("LOOP:kept", d.pc, f"a loop from {insns[t].pc:#x} needs x{uses[0]} at its head, a kept "
                        f"register it writes (no `inv` types it)")
                break
    # JOIN:kept (U22d): a kept register that the edges into a forward join give different types is any word there
    # (no type; a `join` cannot give it one), and the function then needs a type for it, or for a word it computes
    # from it: as the base of a load or a store, or in an argument register of a call or a jump out
    # (`mulShiftAll64`: s4 is `sh` or 0 at +0x124, and `sub a0, a4, s4` reaches the call at +0x14e, measured
    # `[call] a0 carries the callee's parameter `a` and has no type here`). Storing such a word, branching on it or
    # returning it needs no type. A heuristic: a callee may not read the argument
    for x, r in ev["joins"]:
        seen, todo, used = set(), [(x, frozenset([r]))], None
        while todo and used is None:
            y, bad = todo.pop()
            if (y, bad) in seen or not live[y] or not bad:
                continue
            seen.add((y, bad))
            d = insns[y]
            if d.kind in ("ld", "st") and d.rs1 in bad:
                used = y
            elif (d.kind in ("jal", "jalr") and (d.rd == RA or d.rd == 0 and not is_ret(d))
                  and ((d.pc + d.imm) & M32 not in world.stop_addrs or d.kind == "jalr")
                  and any(a in bad for a in ARG_REGS)):
                used = y
            else:
                nb = set(bad)
                if d.kind in writes and d.rd:
                    srcs = (d.rs1, d.rs2) if d.kind == "rop" else (d.rs1,) if d.kind in ("iop", "sh") else ()
                    (nb.add if any(q in bad for q in srcs) else nb.discard)(d.rd)
                todo += [(z, frozenset(nb)) for z in succ_of(y, d, in_state[y])]
        if used is not None:
            u.block("JOIN:kept", insns[used].pc, f"x{r} has different types on the edges into {insns[x].pc:#x} (a join "
                    f"cannot type a kept register), and {insns[used].pc:#x} needs a type for it or a word made from it")
            break
    # CSR (U19d): a CSR instruction on a live path that the tables do not allow (`csrOk`; the checker refuses
    # only the instructions it reaches since U19a)
    csr_live = [k for k, i in enumerate(insns) if i.kind == "csr" and live[k]]
    for k in csr_live:
        i = insns[k]
        b = csr_refusal(i)
        if b:
            u.block(b, i.pc, f"{i.op} x{i.rd}, {csr_name(i.imm)}, {i.rs1}")
    # LOOP:counter (U19d): a CSR read between a live backward edge (no U16 tail) and its target
    csr_reads_live = [k for k in csr_live if csr_reads(insns[k])]
    for k, i in enumerate(insns):
        if not csr_reads_live or not live[k] or i.pc in u.back_tails:
            continue
        if not (i.kind == "br" or (i.kind == "jal" and i.rd == 0)):
            continue
        t = idx.get((i.pc + i.imm) & M32)
        if t is None or t > k:
            continue
        m = next((m for m in csr_reads_live if t <= m <= k), None)
        if m is not None:
            u.spin("LOOP:counter", insns[t].pc, i.pc, f"a loop from {insns[t].pc:#x} that reads "
                   f"{csr_name(insns[m].imm)} at {insns[m].pc:#x}")
    for pc, spk in ev["rets"]:
        if spk != ("SPA", 0):
            u.block("FRAME:inconsistent", pc, "sp is not the entry sp at `ret`")
            sp_bad = True
    for pc, t, _, spk in ev["tails"]:
        # U12: the frame is torn down before a tail call (`keptOk`)
        if spk != ("SPA", 0):
            u.block("FRAME:inconsistent", pc, "sp is not the entry sp at a tail call")
            sp_bad = True
    u.frame_size = -min_c
    has_alloc = any(ok for pc, ok in ev["sp_writes"])
    if any(not ok for pc, ok in ev["sp_writes"]):
        u.frame_shape = "variable"
    elif sp_bad:
        u.frame_shape = "inconsistent"
    elif has_alloc:
        u.frame_shape = "standard"
    elif u.mem["stack_slot"] or u.mem["stack_addr"]:
        u.frame_shape = "inconsistent"
    else:
        u.frame_shape = "none"
    # the screen (rv32::assume::screen): decodes, no call, no jump out, a ret reachable from the entry
    # and from every reachable instruction, no window access the model gets stuck at, no load at a
    # constant address in a loop (U14d), no write to gp, no access at a constant address outside the
    # window that a global variable of the signature cannot hold (U15d)
    u.screen = screen_ok(u, ev, world.stop_addrs)
    u.screen_partial = u.screen or screen_ok(u, ev, world.stop_addrs, partial=True)


def screen_stop_calls(insns, stop_addrs):
    """(U20c) The instructions the screen ends a path at: a `jal` with rd x0 or ra to a stop, or a `jalr`
    with rd x0 or ra through the register the `auipc` just before it set. Index -> whether through a
    register."""
    out = {}
    for k, i in enumerate(insns):
        if i.kind == "jal" and i.rd in (0, 1) and (i.pc + i.imm) & M32 in stop_addrs:
            out[k] = False
        elif i.kind == "jalr" and i.rd in (0, 1) and k > 0:
            p = insns[k - 1]
            if p.kind == "auipc" and p.rd == i.rs1 and p.rd != 0 and \
                    (p.pc + (p.imm << 12) + i.imm) & ~1 & M32 in stop_addrs:
                out[k] = True
    return out


def screen_ok(u, ev, stop_addrs, partial=False):
    """`rv32::assume::screen`. For a `partial` signature (U23c) a loop may read a constant address or a CSR."""
    if u.xs or not u.insns:
        return False
    # U19b, U19c: every CSR instruction, reached or not, is one the checker has a rule for
    if any(i.kind == "csr" and csr_refusal(i) for i in u.insns):
        return False
    # U14d: an access at a constant address in the window that the model gets stuck at
    if u.io_bad:
        return False
    # U15d: a write to gp; an access at a constant address outside the window that no global variable of
    # a signature can hold (outside the data objects, a store to a read-only one, misaligned)
    if u.glob_bad or any(b.startswith("GP:") for b in u.own):
        return False
    insns = u.insns
    # U20c: a call or jump to a stop ends its path
    stops = screen_stop_calls(insns, stop_addrs)
    stop_pcs = {insns[k].pc for k in stops}
    for k, i in enumerate(insns):
        if k in stops:
            continue
        if i.kind == "jal" and i.rd != 0:
            return False
        if i.kind == "jalr" and not is_ret(i):
            return False
    if ev["ctrl"] or ev["jumpreg"] or any(e[0] not in stop_pcs for e in ev["tails"] + ev["calls"]):
        return False
    n = len(insns)
    idx = {i.pc: k for k, i in enumerate(insns)}
    succ = []
    rets = []
    for k, i in enumerate(insns):
        if k in stops:
            succ.append([])
        elif is_ret(i):
            rets.append(k)
            succ.append([])
        elif i.kind in ("jal", "br"):
            t = idx.get((i.pc + i.imm) & M32)
            if t is None:
                return False  # a jump or branch out of the symbol
            succ.append([t] if i.kind == "jal" else [t, k + 1])
        else:
            succ.append([k + 1])
    if not rets:
        return False
    seen = [False] * n
    st = [0]
    while st:
        k = st.pop()
        if not seen[k]:
            seen[k] = True
            st.extend(s for s in succ[k] if s < n)
    pred = [[] for _ in range(n)]
    for k, ss in enumerate(succ):
        for s in ss:
            if s < n:
                pred[s].append(k)
    # U20c: a `jalr` reaches a stop through its register only from the `auipc` just before it
    if any(through and any(p != k - 1 for p in pred[k]) for k, through in stops.items()):
        return False
    back = [False] * n
    st = list(rets) + list(stops)
    while st:
        k = st.pop()
        if not back[k]:
            back[k] = True
            st.extend(pred[k])
    if not (any(seen[r] for r in rets) and all(back[k] for k in range(n) if seen[k])):
        return False
    if partial:
        return True
    # U14d, U15d: no load at a constant address (a window word or a global) inside a loop (between a
    # backward edge and its target)
    reads = [idx[pc] for pc in u.const_reads if pc in idx]
    # U19b: nor a CSR read
    reads += [k for k, i in enumerate(insns) if i.kind == "csr" and csr_reads(i)]
    return not any(t <= m <= k for k in range(n) if seen[k] for t in succ[k] if t <= k for m in reads)


# ---------------------------------------------------------------- the closure

def closure(world, removed, extra=None):
    """The units a checker without the blockers matching `removed` would accept (least fixpoint).

    Returns (ok, why) where `why[u]` is the set of derived CALLEE blockers for a unit whose own
    blockers are all removed but which still is not accepted."""
    def gone(b):
        return any(fnmatch(b, p) for p in removed)
    own_r = {u: {b for b in u.own if not gone(b)} | (extra or {}).get(u, set()) for u in world.units}
    ok = set()
    changed = True

    def callable_(v):
        return v in ok

    while changed:
        changed = False
        for u in world.units:
            if u in ok or own_r[u]:
                continue
            if all(callable_(v) for v in u.callee_units):
                ok.add(u)
                changed = True
    why = {}
    for u in world.units:
        if u in ok:
            continue
        w = {"CALLEE:blocked" for v in u.callee_units if v not in ok}
        if not w and not own_r[u]:
            w = {"CALLEE:cycle"}
        if w:
            why[u] = w
    return ok, why, own_r


def closure_assuming(world, removed=()):
    """The same, where a callee may also be assumed (`--assume`): it passes the screen and
    touches no memory but its stack, the window words the model has a step for (U14d) and global
    variables its signature names (U15d). An assumed callee may be `partial` (U23c): its loops may read a
    constant address or a CSR (`screen_partial`), and its callers are `partial` (U23d).

    Returns the accepted units and those of them that are `partial` only through a `partial` assumed callee."""
    ok, _, own_r = closure(world, removed)
    ok2, loop2 = set(ok), set()
    changed = True
    while changed:
        changed = False
        for u in world.units:
            if u in ok2 or own_r[u]:
                continue

            def c(v):
                return v in ok2 or (v.screen_partial and not v.nonstack)
            if all(c(v) for v in u.callee_units):
                ok2.add(u)
                changed = True
                if not u.partial and any(v in loop2 or (v not in ok2 and not v.screen) for v in u.callee_units):
                    loop2.add(u)
    changed = True
    while changed:
        changed = False
        for u in ok2 - ok - loop2:
            if not u.partial and any(v in loop2 for v in u.callee_units):
                loop2.add(u)
                changed = True
    return ok2, loop2


# ---------------------------------------------------------------- driver

def build(world):
    noreturn = set(world.noreturn_addrs)
    for round_ in range(6):
        for u in world.units:
            classify(world, u, noreturn)
        # structural noreturn: no way to return from the entry
        new = set()
        for u in world.units:
            if u.insns and not u.xs and u.addr not in noreturn and not u.may_return and u.addr not in new:
                new.add(u.addr)
                u.noreturn, u.noreturn_why = True, "structure"
        if not new:
            break
        noreturn |= new
    world.noreturn_addrs = noreturn
    for u in world.units:
        u.noreturn = u.addr in noreturn
    lend(world)
    # (U20c) a function's stops are its own and those of every callee (the record's `stops`)
    for u in world.units:
        u.stops = set(u.own_stops)
    changed = True
    while changed:
        changed = False
        for u in world.units:
            more = set().union(*(v.stops for v in u.callee_units)) - u.stops
            if more:
                u.stops |= more
                changed = True
    # (U23d) a function with a loop without a measure is `partial` (U23b), and so is every caller of a `partial`
    # callee (U23c: a total function may not call one)
    for u in world.units:
        u.partial = bool(u.own_loops)
    changed = True
    while changed:
        changed = False
        for u in world.units:
            if not u.partial and any(v.partial for v in u.callee_units):
                u.partial = True
                changed = True
    return world


def lend(world):
    """(U22d) What a call lends a callee (U22a-c, `Fn.lendOk`), from the kinds of the argument registers at
    each call and tail-call site.

    A function borrows the arguments it uses as the base of a load or a store, its own and those it passes
    to a callee that borrows them (a fixpoint: a ROM jump-table entry `__call_X` borrows what its
    implementation does); a store through one makes the borrow read-write. At a site, each argument the
    callee borrows must be a range the caller can lend:

    - its own argument (`ARG`, `ARGX`): one of its argument borrows holds it (L1, U22a), or a pointer it
      read from a field of one (`LOADED` with an argument root): a borrow whose base is that field (L2,
      U22b, `modem_clock_modem_*_fe_configure`);
    - a stack address (`SPA`, `SPX`): `FRAME:addr-escape` decides (L3, U22c);
    - anything else is refused: a constant address or gp (`CALLEE:cap-global`: a global is no argument
      borrow, the design's L4, question 3 (a)), a pointer a callee returned (`CALLEE:cap-returned`), one
      read at a constant address or rooted at no argument (`CALLEE:cap-loaded`), any other word
      (`CALLEE:cap-unknown`).

    A callee whose borrow of an argument has word fields and is read-write cannot be lent it at all
    (`lendCap`: a read-write range has no fields): `CALLEE:cap-rw-fields`. Not modelled: whether the
    lent range lies inside the caller's (`lendsFrom`), misses its globals (`missesGlobs`) and, read-write,
    its field words (`missesFields`), and whether the caller's field or slot at a callee's field has the
    same value (`fieldsLent`, `stackFieldsLent`). An upper bound.

    A function keeps a lent address (`Fn::keeps_borrow`, the heuristic of U22c, LEND-1) when it stores,
    outside its own stack, a pointer it borrows (an argument it uses as a base, or a field pointer it
    uses as one), or calls a function that does."""
    changed = True
    while changed:
        changed = False
        for u in world.units:
            for pc, v, tail in u.sites:
                kinds = u.site_args[pc][0]
                for j in v.base_ld | v.base_st:
                    k = kinds[j]
                    if k[0] in ("ARG", "ARGX"):
                        to = u.base_st if j in v.base_st else u.base_ld
                        if k[1] not in to:
                            to.add(k[1])
                            changed = True
    for u in world.units:
        bases = u.base_ld | u.base_st
        u.keeps = next(((u.name, pc) for pc, k in u.keep_stores
                        if (k[0] in ("ARG", "ARGX") and k[1] in bases) or (k[0] == "LOADED" and k[1] in u.fields)),
                       None)
        u.keeps_own = u.keeps
    changed = True
    while changed:
        changed = False
        for u in world.units:
            if u.keeps is None:
                v = next((v for v in u.callee_units if v.keeps), None)
                if v is not None:
                    u.keeps = v.keeps
                    changed = True
    for u in world.units:
        u.cap_blocks = {}
        for pc, v, tail in u.sites:
            kinds = u.site_args[pc][0]
            rw_fields = {p[1] for p in v.fields if p[0] == "arg"} & v.base_st
            spk = u.site_args[pc][1]
            for j in sorted(v.base_ld | v.base_st):
                k = kinds[j]
                if j in rw_fields:
                    blk = "CALLEE:cap-rw-fields"
                elif k[0] in ("SPA", "SPX"):
                    why = ("a tail call (the frame is gone at the jump)" if tail else
                           "an indexed stack address" if k[0] == "SPX" else
                           "not inside the frame above sp" if not (spk[0] == "SPA" and spk[1] <= k[1] < 0) else
                           f"the callee may keep it ({v.keeps[0]} stores a borrowed pointer at {v.keeps[1]:#x})"
                           if v.keeps else None)
                    if why is None:
                        continue  # L3 (U22c): a range of the frame lent at a call
                    blk = "FRAME:addr-escape"
                    k = (f"sp{k[1]:+d}" if k[0] == "SPA" else "SPX", why)
                elif k[0] in ("ARG", "ARGX") or (k[0] == "LOADED" and isinstance(k[1], tuple)):
                    continue
                elif k[0] in ("CONSTX", "GP", "GPX") or (k[0] == "CONST" and addr_like(k[1])):
                    blk = "CALLEE:cap-global"
                elif k[0] == "RET":
                    blk = "CALLEE:cap-returned"
                elif k[0] == "LOADED":
                    blk = "CALLEE:cap-loaded"
                else:
                    blk = "CALLEE:cap-unknown"
                u.block(blk, pc, f"a{j} ({k[0]}) to {v.name}" + (f": {k[1]}" if blk == "FRAME:addr-escape" else ""))
                if blk != "FRAME:addr-escape":
                    u.cap_blocks.setdefault(blk, set()).add(v)


def closure_without_rom(world):
    """The firmware's units a checker would accept if every ROM function were (U17d): the ROM's units
    count as accepted and lend nothing (`CALLEE:cap` from a ROM callee is dropped). With `--rom`, what
    `CALL:rom` and `TAIL:rom` removed meant before it (the design's 42)."""
    own_r = {}
    for u in world.units:
        own = set(u.own)
        for b, vs in u.cap_blocks.items():
            if all(v.rom for v in vs):
                own.discard(b)
        own_r[u] = own
    ok = {u for u in world.units if u.rom}
    changed = True
    while changed:
        changed = False
        for u in world.units:
            if u not in ok and not own_r[u] and all(v in ok for v in u.callee_units):
                ok.add(u)
                changed = True
    return {u for u in ok if not u.rom}


def rom_roots(world, ok_all, u, memo):
    """Why the ROM functions `u` reaches keep it out (U17d): for each ROM unit on a path of callees that
    are not accepted, its first own blocker, or `CALLEE:cap` when the caller would lend it a buffer. A
    ROM unit blocked only through its callees gives theirs."""
    out = set()
    for v in u.callee_units:
        out |= {(b, v.name) for b, vs in u.cap_blocks.items() if v.rom and v in vs}
        if v in ok_all:
            continue
        if v.rom:
            if v.addr not in memo:
                memo[v.addr] = set()  # a cycle gives nothing more
                own = {b for b in v.own if not b.startswith("CALLEE:cap")}
                memo[v.addr] = {(first_blocker(own, ORDER_HARD), v.name)} if own else \
                    rom_roots(world, ok_all, v, memo)
            out |= memo[v.addr]
        elif not v.own:
            out |= rom_roots(world, ok_all, v, memo)
    return out


def first_blocker(blockers, order=ORDER):
    def key(b):
        fam = b.split(":")[0]
        return (order.index(fam) if fam in order else 99, b)
    return min(blockers, key=key)


def md_table(headers, rows):
    out = ["| " + " | ".join(headers) + " |", "| " + " | ".join("---" for _ in headers) + " |"]
    for r in rows:
        out.append("| " + " | ".join(str(c) for c in r) + " |")
    return "\n".join(out)


FIXTURE_PROVED = ["nc_sum", "nc_qmul", "nc_pixel_index", "vListInitialise", "vListInitialiseItem",
                  "realtime_getres", "monotonic_getres", "esp_system_get_time_resolution",
                  # U11: a noreturn call behind a `bne` on an argument
                  "check_lock_nonzero", "regdma_link_get_config_mode", "esp_partition_get",
                  # U12: tail calls (`c.j`, `auipc t1` + `jalr x0`) and their targets
                  "xPortCheckValidTCBMem", "xPortcheckValidStackMem", "xPortCheckValidListMem",
                  "esp_ptr_byte_accessible", "esp_efuse_check_errors", "esp_efuse_utility_check_errors",
                  "flash_init_state", "spi_flash_init_chip_state", "mspi_timing_flash_tuning",
                  # U13: a noreturn call behind a `bgeu` on an argument (`assert(x <= N)`)
                  "esp_mspi_get_io", "pmu_hp_system_power_param_default",
                  "pmu_hp_system_clock_param_default", "pmu_hp_system_digital_param_default",
                  "pmu_hp_system_analog_param_default", "pmu_hp_system_retention_param_default",
                  "pmu_lp_system_power_param_default", "pmu_lp_system_analog_param_default",
                  # U14b: a `lw` of a word of the peripheral window
                  "esp_hw_stack_guard_get_pc", "efuse_hal_get_minor_chip_version", "get_act_lp_dbias",
                  "efuse_hal_blk_version", "rv_utils_dbgr_is_attached", "efuse_hal_get_major_chip_version",
                  "efuse_hal_get_disable_wafer_version_major", "esp_hw_stack_guard_get_fired_cpu",
                  "esp_cache_err_has_active_err", "esp_reset_reason_get_hint", "rtc_clk_slow_src_get",
                  "spimem_flash_ll_get_source_freq_mhz", "mmu_ll_check_valid_paddr_region.isra.0",
                  "esp_hw_stack_guard_get_bounds", "esp_cache_err_get_panic_info", "efuse_hal_chip_revision",
                  "rtc_clk_slow_freq_get_hz", "get_act_hp_dbias", "panic_soc_check_pseudo_cause",
                  # U14c: a `sw` of a word of the peripheral window outside `ioDeny`
                  "spi_flash_encryption_hal_disable", "esp_reset_reason_set_hint", "rtc_clk_32k_enable.part.0",
                  "rtc_clk_32k_enable", "rtc_clk_32k_disable_external", "rtc_time_get",
                  "esp_crypto_dpa_protection_startup", "__esp_sys_init_fn_esp_security_init",
                  # U15a: `global SYM ro|rw` lines
                  "xTaskGetTickCount", "vTaskSuspendAll", "vPortYieldFromISR", "charge_pump_init",
                  # U15b: callees with global variables
                  "spi_flash_op_lock", "main_flash_op_status", "spi_flash_set_erasing_flag",
                  "spi_flash_cache_enabled", "cache_hal_is_cache_enabled", "s_get_cache_state",
                  # U15c: gp-relative globals (`in gp: int(__global_pointer$)`)
                  "modem_clock_device_context", "instance", "esp_register_shutdown_handler",
                  "esp_flash_app_enable_os_functions", "MODEM_CLOCK_instance", "modem_clock_domain_icg_config",
                  # U15d: candidates the recount added (globals, gp, an address plus an index)
                  "mmu_hal_ctx_init", "spi_flash_brownout_need_reset", "vTaskInternalSetTimeOutState",
                  "xTaskGetCurrentTaskHandleForCore", "xTaskGetSchedulerState", "intr_handler_get",
                  "intr_handler_set", "esp_app_format_init_elf_sha256.part.0",
                  # U16: backward edges into a shared tail
                  "charge_pump_enable", "s_update_cache_state", "spi_flash_chip_gd_detect_size",
                  "spi_flash_chip_generic_detect_size", "esp_ptr_executable", "memspi_host_read_data_slicer",
                  "memspi_host_write_data_slicer", "__bufio_setvbuf", "vTaskGetSnapshot", "panic_soc_fill_info",
                  # U18b: word fields of an argument's borrow (one level)
                  "pmu_hal_hp_set_sleep_active_backup_enable", "pmu_hal_hp_set_sleep_active_backup_disable",
                  "pmu_hal_hp_set_sleep_modem_backup_enable", "pmu_hal_hp_set_sleep_modem_backup_disable",
                  "pmu_hal_hp_set_modem_active_backup_enable", "pmu_hal_hp_set_modem_active_backup_disable",
                  "spi_flash_hal_check_status", "spi_flash_hal_gpspi_check_status",
                  # U18c: the clock registers of MODEM_SYSCON and MODEM_LPCON, through one or two levels of fields
                  "modem_clock_hal_enable_modem_common_fe_clock", "modem_clock_hal_enable_modem_private_fe_clock",
                  "modem_clock_hal_deselect_all_ble_rtc_timer_lpclk_source",
                  "modem_clock_hal_deselect_all_coex_lpclk_source", "modem_clock_hal_deselect_all_wifi_lpclk_source",
                  "modem_clock_wifi_mac_configure", "modem_clock_wifi_bb_configure", "modem_clock_wifi_apb_configure",
                  "modem_clock_wifi_bb_44m_configure", "modem_clock_ble_mac_configure",
                  "modem_clock_ble_i154_bb_configure", "modem_clock_bt_apb_configure",
                  "modem_clock_bt_peripheral_configure", "modem_clock_etm_configure",
                  "modem_clock_data_dump_configure", "modem_clock_coex_configure",
                  # U19b: CSR reads of csrRead (and the callees of `esp_log_timestamp` that U19b proved)
                  "panic_prepare_frame_from_ctx", "xPortInIsrContext", "xTaskGetTickCountFromISR",
                  # U19c: writes of mintthresh
                  "vPortEnterCritical", "xPortSetInterruptMaskFromISR", "vPortClearInterruptMaskFromISR",
                  "__atomic_fetch_or_8", "_multi_heap_lock", "esp_cache_sync_ops_enter_critical_section",
                  "periph_rcc_enter", "periph_rcc_acquire_enter", "periph_rcc_release_enter",
                  # U21b: the words U21a opened in CACHE and MSPI0 (XTS_AES)
                  "esp_cache_err_clear_active_err", "panic_clear_active_interrupts",
                  "spi_flash_encryption_hal_enable", "spi_flash_encryption_hal_destroy",
                  "spi_flash_encryption_hal_enable_pseudo_rounds",
                  # U22b: a field of an argument's borrow lent to a callee (L2)
                  "modem_clock_modem_adc_common_fe_configure", "modem_clock_modem_private_fe_configure"]
# (U20b, U20c) The functions `safe prove` proves `proved_may_stop` (fixture `.ann`s), name -> (their stops, whether
# they may return). The model must make them candidates with these stops; a function of FIXTURE_PROVED has none
FIXTURE_PROVED_STOP = {
    # U20b: stop calls in leaves, and the closed set of vPortExitCritical and vPortClearInterruptMaskFromISR
    "rtc_clk_xtal_freq_get": (("__assert_func",), True), "mmu_hal_pages_to_bytes": (("abort",), True),
    "pcTaskGetName": (("__assert_func",), True), "xTaskGetIdleTaskHandleForCore": (("__assert_func",), True),
    "vPortExitCritical": (("__assert_func",), True),
    "prvDeleteTCB.part.0": (("__assert_func",), False),  # `ensures false` (question 7 (a))
    # U20c: callees that may stop; the callers hold their stops
    "esp_clk_xtal_freq": (("__assert_func",), True), "rtc_clk_cpu_freq_mhz_to_config": (("__assert_func",), True),
    "periph_rcc_exit": (("__assert_func",), True), "periph_rcc_acquire_exit": (("__assert_func",), True),
    "periph_rcc_release_exit": (("__assert_func",), True),
    "esp_cache_sync_ops_exit_critical_section": (("__assert_func",), True),
    "_multi_heap_unlock": (("__assert_func",), True), "prvIsQueueEmpty": (("__assert_func",), True),
    "xQueueGetMutexHolder": (("__assert_func",), True),
    "esp_register_freertos_idle_hook_for_cpu": (("__assert_func",), True),
    "esp_register_freertos_idle_hook_for_cpu.part.0": (("__assert_func",), True),
    "esp_register_freertos_tick_hook_for_cpu": (("__assert_func",), True),
    "esp_register_freertos_tick_hook_for_cpu.part.0": (("__assert_func",), True),
    "esp_rtc_get_time_us": (("__assert_func",), True), "esp_clk_slowclk_cal_set": (("__assert_func",), True),
    "modem_clock_i2c_master_configure": (("__assert_func",), True),
    "enable_timer_group0_for_calibration": (("__assert_func",), True),
    # U21c: INTPRI + 0x90 (IO-4); the stop is vPortExitCritical's, their own call to it is dead under `c = 0`
    "esp_crosscore_int_send": (("__assert_func",), True), "esp_crosscore_int_send_yield": (("__assert_func",), True),
}
# (U20d) Never return, every path ending at a stop: `safe check` says `checked` with `ensures false` and `stack 16`
# (measured, no fixture `.ann`), and `[ret]` without `ensures false`
FIXTURE_CHECKED_STOP = {
    "intr_get_item.part.0": (("__assert_func",), False),
    "memspi_host_erase_block.part.0": (("__assert_func",), False),
    "regdma_find_module_link_head.part.0": (("__assert_func",), False),
    "spi_timing_get_flash_timing_param": (("abort",), False),
}
FIXTURE_STOPS = {0x40803FC0: "abort", 0x40804036: "__assert_func"}
# (U23b, U23c) The functions `safe prove` proves `proved_may_loop` (fixture `.ann`s), name -> (the heads of their loops
# without `decreases`, by address as `loops NAME+0xOFF@0xADDR`; their `partial` callees, `loops via NAME`; their stops).
# The model must make them `partial` candidates with these heads and callees; a function of FIXTURE_PROVED or
# FIXTURE_PROVED_STOP is not `partial`. The model's stops need only be among these: a stop call behind a branch on an
# argument is dead in the model (n1, U11) when the `.ann` could rule it out, and the `.ann` need not (`div = 0` before
# `abort` in rtc_clk_cpu_freq_to_xtal)
FIXTURE_PROVED_LOOP = {
    # U23b: waits for a word read through a field (leaves), and vPortYield's wait for INTPRI + 0x90 (IO-4)
    "spi_flash_hal_poll_cmd_done": ((0x408024D4,), (), ()),
    "spi_flash_hal_gpspi_poll_cmd_done": ((0x40801FA2,), (), ()),
    "vPortYield": ((0x4080482E,), (), ("__assert_func",)),
}
# The same with `--rom`
FIXTURE_PROVED_LOOP_ROM = {
    # U23b: waits for a PCR bit, then a tail call of the ROM's ets_update_cpu_frequency
    "rtc_clk_cpu_freq_to_xtal": ((0x40800D56,), (), ("abort",)),
    "rtc_clk_cpu_freq_to_rc_fast": ((0x40803586,), (), ()),
    # U23c: the ROM's `mcycle` wait, its jump-table entry and their callers; the callers of rtc_clk_cpu_freq_to_xtal
    "ets_delay_us": ((0x4001BF80,), (), ()), "__call_ets_delay_us": ((), ("ets_delay_us",), ()),
    "rtc_dig_clk8m_enable": ((), ("__call_ets_delay_us",), ()),
    "rtc_dig_clk8m_disable": ((), ("__call_ets_delay_us",), ()),
    "rtc_clk_8m_enable": ((), ("__call_ets_delay_us",), ()),
    "rtc_clk_fast_src_set": ((), ("__call_ets_delay_us",), ("abort",)),
    "rtc_clk_cpu_set_to_default_config": ((), ("rtc_clk_cpu_freq_to_xtal",), ("abort", "__assert_func")),
    "rtc_clk_cpu_freq_set_xtal": ((), ("rtc_clk_cpu_set_to_default_config",), ("abort", "__assert_func")),
    # U23d: the ROM's leaves that the model newly counts, each waiting for a peripheral bit (`tests/rv32/fixtures/`)
    "phy_pwdet_wait_idle": ((0x4000462C,), (), ()),
    "phy_wait_freq_set_busy": ((0x40002C90,), (), ()),
    "usb_serial_device_rx_one_char_block": ((0x400250B0,), (), ()),
    "ets_efuse_read": ((0x4001F126, 0x4001F12E), (), ()),
    "ets_sha_enable": ((0x4002616E,), (), ()),
    "uart_hal_init_reset": ((0x40038A00, 0x40038A34), (), ()),
}
# (U23c) Assumed with a `partial` signature only: the screen refuses its loop's CSR read for a total one (U19b) and
# accepts it for a `partial` one (`rtc_dig_clk8m_enable --assume ets_delay_us=...`, measured `proved_assuming`)
FIXTURE_SCREEN_PARTIAL_ROM = ["ets_delay_us"]
# (U23c) `safe check` says `checked` with these loops (scratch `.ann`s, not committed) and Lean does not finish in
# 600 s (`NOT PROVED (timeout)`): no fixture, no proof. Stops: the model's
FIXTURE_CHECKED_LOOP_ROM = {
    "pvt_func_enable": ((), ("__call_ets_delay_us",), ()),
    "pvt_auto_dbias_init": ((), ("__call_ets_delay_us",), ()),
    "rtc_clk_cpu_freq_to_pll_160_mhz": ((0x4080363A,), ("pvt_auto_dbias_init", "pvt_func_enable"),
                                        ("__assert_func", "abort")),
}
FIXTURE_BLOCKED = {  # name -> a blocker it must have, or a tuple of them (the doc's own notes on why the checker
    # refuses it)
    # U20d: noreturn callees that are no stop. `panic_abort` and `esp_restart_noos` (measured `[call]`, not in the
    # closed set); `_vector_table` is `j _panic_handler`, no function of the ABI; `prvDeleteTCB` calls
    # `prvDeleteTCB.part.0`, which never returns (an `ensures false` callee, refused: the design's question 7 (a))
    "esp_system_abort": "CALL:noreturn", "panic_restart": "CALL:noreturn", "_vector_table": "CALL:noreturn",
    "prvDeleteTCB": "CALL:noreturn",
    "delay_us": "CALL:rom",  # without `--rom`; with it, two functions of that name (`SELECT`)
    # lends its stack slot (`sw a0, 12(sp)`, `addi a0, sp, 12`) read-write to `_lock_close`, which writes 0 there
    # and keeps no pointer: L3 since U22c (model, not run: `_lock_close` calls `vQueueDelete`, which is blocked
    # through its own callees, so no closed set reaches this call). Before U22d: FRAME:addr-escape
    "__retarget_lock_close": "CALLEE:blocked",
    # writes FUNC_CTRL of HP_APM, LP_APM and CPU_APM, blocks of `ioDeny` (U14c; before U21a this was
    # `esp_cache_err_clear_active_err`, whose CACHE word U21a opened)
    "apm_hal_enable_ctrl_filter_all": "PERIPH:store-deny",
    # U15c: the loop bound is `s_log_cache_entry_count`, a value read from memory
    "fix_cache_generation_overflow": "GLOBAL:value",
    "call_start_cpu0": "GP:write",  # `auipc gp` / `addi gp` at start-up (U15c: gp is never written)
    # U18d: what the word fields leave out (the design's "38 の分類"). `spi_flash_hal_poll_cmd_done` and its gpspi twin
    # (`LOOP:poll-loaded`, proved_may_loop since U23b) moved to FIXTURE_PROVED_LOOP in U23d
    "uxListRemove": "MEM:loaded-ptr-store",  # clears the item's own `pvContainer` (+0x10)
    "vListInsertEnd": "MEM:loaded-ptr-store",  # writes `pxIndex->pxPrevious`, a field it reads
    "pvTaskIncrementMutexHeldCount": "MEM:loaded-ptr-global",  # `pxCurrentTCBs`, read three times
    # walks `vector_desc_head` to NULL (`LOOP:list`, a mark since U23d), the head read at a constant address
    "find_desc_for_int.constprop.0": "MEM:loaded-ptr-global",
    # U21d: waits twice for XTS_STATE, against `li a3, 1` and `li a3, 3` set before each loop head (measured
    # `[rank]` at +0xe and +0x30; `LOOP:poll`, a mark since U23d); it also stores to XTS_RELEASE, a word U21a left in
    # `ioDeny`
    "spi_flash_encryption_hal_done": "PERIPH:store-deny",
    # U21d: the loop counter is s0 (measured `[edge] ... i >= 0 does not follow`); it also stores to
    # MMU_ITEM_INDEX, a word U21a left in `ioDeny`. (`mmu_hal_vaddr_to_paddr` jumps back to its `abort` call after
    # writing s0, which a `join` at the call accepts: measured, only its MMU_ITEM_INDEX stores are refused)
    "mmu_hal_paddr_to_vaddr": ("LOOP:kept", "PERIPH:store-deny"),
    "esp_mspi_pin_reserve": "LOOP:kept",  # `for (s0 = 0; s0 != 6; s0++)` around two calls (measured `[edge]`)
    "__ultoa_invert": "LOOP:kept",  # the digit pointer s3 (U17c, measured `[store]`)
    # U22d: s4 is `sh` or 0 at the join at +0x124 and reaches __shiftright128's `in a0` at +0x14e (measured `[call] a0
    # carries the callee's parameter `a` and has no type here`, scratch .anns with the closed set, --rom)
    "mulShiftAll64": "JOIN:kept",
    # U19c: its first instruction, `csrw mscratch, t0`, writes a CSR outside csrWrite (measured `[profile]`)
    "rv_core_critical_regs_save": "CSR:mscratch",
}
# Candidates of the model that the checker refuses (U18d): where a field points is the `.ann`'s value, which
# the model does not see, and the model does not check an index against its bound. Name -> why
FIXTURE_MODEL_ONLY = {
    "pau_hal_set_regdma_entry_link_addr": "stores to PAU, a block of `ioDeny` (U18c, measured `[store]`)",
    "pau_hal_set_regdma_wait_timeout": "stores to PAU, a block of `ioDeny` (U18c, measured `[store]`)",
    "spi_flash_hal_gpspi_device_config": "stores to SPI2, a block of `ioDeny` (U18d, measured `[store]`)",
    "uart_hal_write_txfifo": "`slli 16; srli 16` leaves the length only an upper bound, so the index of `lbu` "
                             "has no bound (the design's estimate, not run)",
    # U22d: candidates since `fieldless` went (U22b); the field `+4` is the SPI block the context points at
    "spi_flash_hal_configure_host_io_mode": "stores to MSPI1 through the field `+4`, a block of `ioDeny` (U22d, "
                                            "measured `[store]` at +0x3e)",
    "spi_flash_hal_gpspi_configure_host_io_mode": "stores to SPI2 through the field `+4`, a block of `ioDeny` (U22d, "
                                                  "measured `[store]` at +0x1e)",
}
# The same with `--rom` (U22d)
FIXTURE_MODEL_ONLY_ROM = {
    "__esp_sys_init_fn_init_disable_rtc_wdt": "lends a frame range whose field is LP_WDT (0x600B1C00) to the ROM's "
                                              "wdt_hal_write_protect_disable, which then stores to LP_WDT, a block of "
                                              "`ioDeny` (U22b, measured `[store]`, `a_call_lends_word_fields`)",
}
# With `--rom` (U17d): the sets `safe prove --rom` proves (U17a, U17b; firmware callers and ROM functions),
# and what keeps the others out
FIXTURE_PROVED_ROM = ["cache_hal_get_cache_line_size", "__shiftright128", "esp_reset_reason_init",
                      "esp_clk_cpu_freq", "multi_heap_in_rom_init", "esp_rom_get_bootloader_offset",
                      "__esp_sys_init_fn_init_bootloader_offset", "Cache_Get_Line_Size", "__lshrdi3", "__ashldi3",
                      "rtc_get_reset_reason", "ets_get_cpu_frequency", "ets_update_cpu_frequency",
                      "ets_get_bootloader_offset", "multi_heap_os_funcs_init", "__call_Cache_Get_Line_Size",
                      # U19b: `rdcycle` and the ROM's ets_get_cpu_frequency; U19c: the ROM's mintthresh write
                      "esp_log_early_timestamp", "esp_log_timestamp", "__call_ets_get_cpu_frequency",
                      "esprv_intc_int_set_threshold",
                      # U22a: an argument borrow lent to the ROM's systimer_hal_init (L1, `rom:` names the ROM's)
                      "systimer_hal_init", "rom:systimer_hal_init", "__call_systimer_hal_init",
                      # U22b: word fields lent to the ROM's wdt_hal_* (L2)
                      "esp_task_wdt_impl_timer_feed", "esp_task_wdt_impl_timer_restart",
                      "esp_task_wdt_impl_timeout_triggered", "wdt_hal_write_protect_disable", "wdt_hal_feed",
                      "wdt_hal_write_protect_enable", "wdt_hal_enable", "wdt_hal_handle_intr",
                      # U22c: a range of the frame lent read-only (L3)
                      "esp_panic_handler_disable_timg_wdts", "wdt_hal_disable"]
FIXTURE_BLOCKED_ROM = {
    # two functions of that name (`--function` cannot select them); until U23d also CALLEE:blocked, its ROM callee
    # ets_delay_us waiting for `mcycle` (FIXTURE_PROVED_LOOP_ROM since U23c)
    "delay_us": "SELECT:duplicate-name",
    # U17c: the `__clz_tab` index is a `srl` by a register (`proved_assuming` with both callees assumed; the
    # model does not see that the screen passes them, so it does not count the caller with --assume either)
    "__udivdi3": "MEM:unknown-base",
    "rtc_time_us_to_slowclk": "CALLEE:blocked",
    # U20d: the ROM's `abort` (0x40025e38) is no stop (measured `[call]`, `--rom`, with a `join` at +0x10)
    "__addvsi3": "CALL:noreturn",
    "apm_hal_enable_ctrl_filter_all": "PERIPH:store-deny",
}


def rom_section(P, world, U, ok_all, ok0, ok_asm, eff, stubs):
    """The ROM image's part of the report (`--rom`, U17d)."""
    R = [u for u in world.units if u.rom]
    entries = {a for _, a, _ in stubs}
    fns = [u for u in R if u.addr not in entries]
    objs = [d for d in world.data if rng(d[0], ROM_DATA) or rng(d[0], ROM_MASK)]
    P("== the ROM image (--rom, U17d) ==")
    P(f"ROM functions: {len(fns)}, of which candidates (closed sets in the ROM): "
      f"{sum(1 for u in fns if u in ok_all)}; jump-table entries: {len(entries)}; objects a `global` line may "
      f"name: {len(objs)} (read-write {sum(1 for d in objs if d[3])})")
    sites = Counter()
    for u in U:
        for c in u.calls + u.tails:
            if c["kind"] in ("rom-fn", "rom"):
                cu = world.by_addr.get(c["target"])
                sites["to an entry" if cu is not None and cu.addr in entries else
                      "to a ROM function" if cu is not None else "to no entry or function (CALL:rom, TAIL:rom)"] += 1
    P("firmware call sites into the ROM: " + ", ".join(f"{k} {v}" for k, v in sorted(sites.items())))
    # the ROM callees of the firmware, through their entries
    callers, nsites = defaultdict(set), Counter()
    for u in U:
        for c in u.calls + u.tails:
            cu = world.by_addr.get(c["target"]) if c["kind"] == "rom-fn" else None
            if cu is None:
                continue
            imp = cu.callee_units[0] if cu.addr in entries and cu.callee_units else cu
            callers[imp].add(u)
            nsites[imp] += 1
    rows = []
    for imp in sorted(callers, key=lambda v: (-len(callers[v]), v.name)):
        st = "candidate" if imp in ok_all else first_blocker(eff[imp], ORDER_HARD)
        cap = "yes" if any(k.startswith("arg") for k in imp.mem) else ""
        rows.append((imp.name, nsites[imp], len(callers[imp]), st, cap,
                     ",".join(sorted(b for b in imp.own if not b.startswith("CALLEE:cap"))) or "-"))
    P("ROM callees (implementations, through their entries; `lends` = touches memory through an argument, "
      "so a caller would lend it a buffer, CALLEE:cap):")
    P(md_table(["callee", "call sites", "callers", "status", "lends", "own blockers"], rows))
    # the firmware functions that only the ROM keeps out
    free = closure_without_rom(world)
    new = sorted(free - ok0, key=lambda u: u.addr)
    memo = {}
    groups = defaultdict(list)
    for u in new:
        roots = rom_roots(world, ok_all, u, memo)
        groups[tuple(sorted({b for b, _ in roots}))].append((u, sorted({n for _, n in roots})))
    seen = {}

    def via_rom(u):
        """`u` calls into the ROM, directly or through callees."""
        if u.addr not in seen:
            seen[u.addr] = False
            seen[u.addr] = any(v.rom or via_rom(v) for v in u.callee_units)
        return seen[u.addr]
    through = sorted((u for u in ok0 if via_rom(u)), key=lambda u: u.addr)
    P(f"firmware functions accepted if every ROM function were (CALL:rom and TAIL:rom removed before --rom): "
      f"{len(free)}; of them accepted now {len(free & ok0)}, kept out by ROM callees {len(new)}")
    P(f"candidates that call into the ROM (directly or through callees): {len(through)}; more with --assume "
      f"callees: {sum(1 for u in ok_asm - ok0 if via_rom(u))}")
    rows = []
    for key in sorted(groups, key=lambda k: (-len(groups[k]), k)):
        names = [u.name for u, _ in groups[key]]
        via = sorted({n for _, ns in groups[key] for n in ns})
        rows.append((" + ".join(key) or "(none)", len(names), ", ".join(via), ", ".join(names)))
    P(md_table(["why (the ROM callees' blockers)", "functions", "ROM callees", "functions"], rows))
    P("candidates that call into the ROM: " + ", ".join(u.name for u in through))
    P("more with --assume callees: " + ", ".join(sorted(u.name for u in ok_asm - ok0 if via_rom(u))))
    P("")


def report_indirect(world, baseline):
    """Firmware gained by ignoring indirect transfers. Their destinations are still unknown."""
    expanded = closure(world, INDIRECT)[0]
    added = sorted((u for u in expanded - baseline if not u.rom), key=lambda u: u.addr)
    counts = Counter()
    direct = 0
    for u in added:
        calls = [e["pc"] for e in u.calls if e["kind"] == "reg"]
        sites = [(pc, "call") for pc in calls] + [(pc, "jump") for pc in u.indirect_jumps]
        if not sites:
            print(f"{u.addr:#x} {u.name} transitive")
            continue
        direct += 1
        for pc, kind in sorted(sites):
            k = u.cfg[4][pc]
            i = u.insns[k]
            tag, value = u.cfg[1][k][0][i.rs1]
            if tag == "LOADED" and value == "glob":
                source = "global"
            elif tag == "LOADED" and isinstance(value, tuple) and value[0] == "arg":
                source = "field"
            elif tag == "ARG":
                source = "argument"
            else:
                source = "other"
            counts[kind, source] += 1
            print(f"{pc:#x} {u.name} {kind} x{i.rs1} {source} {tag} {value}")
    print(f"firmware: +{len(added)} ({direct} direct, {len(added) - direct} transitive)")
    for (kind, source), n in sorted(counts.items()):
        print(f"{kind} {source}: {n}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("elf", nargs="?", default=DEFAULT_ELF)
    ap.add_argument("--rom", metavar="ROM.elf",
                    help="the ROM image (`safe check --rom`): its functions, jump-table entries and objects join "
                         "the world (unit U17d)")
    ap.add_argument("--no-build", action="store_true", help="do not run cargo build for the dump example")
    ap.add_argument("--dump", help="read this dump instead of running the example")
    ap.add_argument("--json", help="write one record per function to this file")
    ap.add_argument("--list", metavar="PATTERN", help="list the functions with an own blocker matching PATTERN (fnmatch)")
    ap.add_argument("--only", metavar="PATTERN", help="with --list: only those whose blockers are all matched by PATTERN")
    ap.add_argument("--show", nargs="+", metavar="NAME", help="print the classification of these functions")
    ap.add_argument("--indirect", action="store_true",
                    help="show firmware candidates gained by ignoring register calls and jumps, with each site's source")
    ap.add_argument("--smallest", type=int, default=25, help="how many smallest candidates to print")
    ap.add_argument("--n1-branches", choices=["eq", "all"], default="all",
                    help="which branches give the facts that can rule out a path to a noreturn call (U11): "
                         "`beq`/`bne` and the comparisons as the checker does (U13), or `beq`/`bne` only "
                         "(the checker before U13)")
    ap.add_argument("--rules", choices=["strict", "lenient"], default="strict",
                    help="how the instructions the rule table lacks are modelled (see STRICT)")
    a = ap.parse_args()
    global STRICT
    STRICT = a.rules == "strict"
    if a.n1_branches == "eq":
        FACT_BRANCHES.difference_update({"blt", "bge", "bltu", "bgeu"})
    dump = a.dump or run_dump(a.elf, not a.no_build)
    syms, rom, objs, _ = read_dump(dump)
    total_syms = len(syms)
    rom_syms, rom_objs, rom_stubs = [], [], []
    if a.rom:
        r_syms, _, r_objs, rom_stubs = read_dump(run_dump(a.rom, not (a.no_build or a.dump), "rv32_coverage_rom.tsv"))
        rom_syms, rom_objs = rom_parts(r_syms, r_objs, rom_stubs)
    world = build(World(syms + rom_syms, rom, objs + rom_objs))
    # the counts are of the firmware's functions; the ROM's are callees, counted apart
    U = [u for u in world.units if not u.rom]

    def app(ok):
        return {u for u in ok if not u.rom}

    ok_all, why0, _ = closure(world, [])
    if a.indirect:
        report_indirect(world, ok_all)
        return 0
    # before U18: no word fields, so every access through a loaded pointer blocks (U18d)
    ok_nofield = app(closure(world, [], {u: {"MEM:loaded-ptr-field"} for u in world.units if u.field_pcs})[0])
    ok0 = app(ok_all)
    ok_task = app(closure(world, ["RULE:*"])[0])
    ok_asm, loop_asm = closure_assuming(world)
    ok_asm, loop_asm = app(ok_asm), app(loop_asm)
    eff = {u: (set(u.own) | why0.get(u, set())) for u in world.units}
    status = {}
    for u in world.units:
        if u in ok_all:
            status[u] = "candidate"
        else:
            status[u] = "blocked"

    if a.show:
        for name in a.show:
            for u in world.units:
                if name in u.names:
                    print(f"{u.name} @ {u.addr:#x} size {u.size} insns {len(u.insns)} aliases {u.names[1:]}"
                          + (" (ROM image)" if u.rom else ""))
                    print(f"  status: {status[u]}; screen: {u.screen}; noreturn: {u.noreturn} ({u.noreturn_why})")
                    if u.stops:
                        print("  stops (U20): " + ", ".join(f"{world.stop_addrs[t]}@{t:#x}" for t in sorted(u.stops))
                              + "; own (CALL:stop): " + ", ".join(f"{world.stop_addrs[t]} at "
                                                                  + ",".join(f"{pc:#x}" for pc in pcs)
                                                                  for t, pcs in sorted(u.own_stops.items())))
                    if u.partial:
                        print("  may loop (U23): " + (", ".join(f"{'/'.join(sorted(fs))} at {h:#x}" for h, fs in
                                                                 sorted(u.own_loops.items())) or "-")
                              + "; partial callees: " + (", ".join(u.partial_callees()) or "-"))
                    if u.dead_pcs:
                        print(f"  dead under an entry constraint (n1, U11): {len(u.dead_pcs)} instructions from {min(u.dead_pcs):#x}")
                    print(f"  frame: {u.frame_shape} {u.frame_size}; addr_taken {u.addr_taken}; escape {u.addr_escape}; loops {u.loops}")
                    print(f"  mem: {dict(u.mem)}")
                    print(f"  calls: {u.calls}; tails: {u.tails}")
                    for b in sorted(eff[u]):
                        print(f"  blocker {b}: {u.reasons.get(b, '')}")
                    for b in MAY_LOOP:
                        if u.reasons.get(b):
                            print(f"  loop mark {b}: {u.reasons[b]}")
        return 0
    if a.list:
        for u in world.units:
            bs = {b for b in u.own if fnmatch(b, a.list)}
            if bs and (not a.only or all(fnmatch(b, a.only) for b in u.own)):
                print(f"{u.addr:#x} {u.size:5d} {u.name} {sorted(u.own)}")
        return 0

    # ----- report
    sized = [u for u in U if u.insns]
    out = []
    P = out.append
    P(f"ELF: {os.path.relpath(a.elf, ROOT) if a.elf.startswith(ROOT) else a.elf}; rules: {a.rules}")
    P(f"function symbols (STT_FUNC, in a section): {total_syms}")
    P(f"distinct entry addresses: {len(U)} (aliases: {total_syms - len(U)}); with code bytes: {len(sized)}; size 0: {len(U) - len(sized)}")
    P(f"instructions decoded: {sum(len(u.insns) for u in U)}; undecodable parcels: {sum(len(u.xs) for u in U)}")
    P(f"ROM symbols (absolute, 0x40000000..0x407fffff): {len(rom)}")
    P("")
    P("== status (units = distinct entry addresses) ==")
    P(f"candidate now (closed call sets, every rule the checker has): {len(ok0)}")
    P(f"candidate if the rule table had every instruction (ignoring RULE:*): {len(ok_task)}")
    P(f"candidate now, also allowing --assume callees (screen-passing leaves): {len(ok_asm)}; of them `partial` only "
      f"through a `partial` assumed callee (U23c): {len(loop_asm)}"
      + (" (" + ", ".join(sorted(u.name for u in loop_asm)) + ")" if loop_asm else ""))
    P(f"candidate without word fields (before U18, every access through a loaded pointer blocks): {len(ok_nofield)}; "
      f"functions with an access the fields accept: {sum(1 for u in U if u.field_pcs)}")
    P("candidates through word fields: " + ", ".join(sorted(u.name for u in ok0 - ok_nofield)))
    dead_us = [u for u in U if u.dead_pcs]
    P(f"paths to a noreturn call that an entry constraint can rule out (n1, U11; branches: "
      f"{', '.join(sorted(FACT_BRANCHES))}): {len(dead_us)} functions, {sum(len(u.dead_pcs) for u in dead_us)} "
      f"instructions; still calling a noreturn function on a live path: "
      f"{sum(1 for u in U if 'CALL:noreturn' in u.own)} functions")
    P(f"stops (U20b, by address): " + ", ".join(f"{nm}@{t:#x}" for t, nm in sorted(world.stop_addrs.items()))
      + f"; calling one on a live path (CALL:stop, no blocker): {sum(1 for u in U if u.own_stops)} functions, "
      f"{sum(len(p) for u in U for p in u.own_stops.values())} sites; with stops, own or a callee's (U20c): "
      f"{sum(1 for u in U if u.stops)}")
    may_stop = sorted((u for u in ok0 if u.stops and not u.partial), key=lambda u: u.addr)
    always = [u for u in may_stop if not u.may_return]
    P(f"candidates that may stop and do not loop (proved_may_stop): {len(may_stop)}; of them never return, every path ending at a "
      f"stop (the `.ann` needs `ensures false`, the design's question 7): {len(always)}; by stop: "
      + ", ".join(f"{nm} {sum(1 for u in may_stop if t in u.stops)}" for t, nm in sorted(world.stop_addrs.items())))
    P("  that may return: " + ", ".join(u.name for u in may_stop if u.may_return))
    P("  that never return: " + ", ".join(u.name for u in always))
    # (U23d) loops without a measure (U23b) and `partial` callees (U23c)
    may_loop = sorted((u for u in ok0 if u.partial), key=lambda u: u.addr)
    fams_n = Counter(f for u in may_loop for f in set().union(*u.own_loops.values()))
    P(f"candidates that may loop (proved_may_loop, U23): {len(may_loop)}; with an own loop without a measure: "
      f"{sum(1 for u in may_loop if u.own_loops)}; that may also stop: {sum(1 for u in may_loop if u.stops)}; by family: "
      + (", ".join(f"{f} {n}" for f, n in sorted(fams_n.items())) or "-")
      + f"; functions with an own loop of MAY_LOOP: {sum(1 for u in U if u.own_loops)}")
    P("  own loops: " + ", ".join(u.name + " (" + ", ".join(f"{'/'.join(sorted(fs))}@{h:#x}" for h, fs in
                                                             sorted(u.own_loops.items())) + ")"
                                  for u in may_loop if u.own_loops))
    P("  through partial callees only: " + ", ".join(f"{u.name} (via {', '.join(u.partial_callees())})"
                                                     for u in may_loop if not u.own_loops))
    P("  with a live point that reaches no return, tail call or stop (the (v1) screen refuses it without `ensures "
      "false`): " + (", ".join(f"{u.name} at {u.no_exit:#x}" for u in may_loop if u.no_exit is not None) or "none"))
    P("")
    # profile
    prof = Counter()
    for u in U:
        for b in {b for b in u.own if b.startswith("PROFILE")}:
            prof[b] += 1
    P("== profile (any parcel outside RV32IMC) ==")
    P(md_table(["blocker", "functions"], sorted(prof.items(), key=lambda kv: -kv[1])))
    P(f"functions with at least one: {sum(1 for u in U if any(b.startswith('PROFILE') for b in u.own))}")
    P("")
    # CSR instructions (U19): the tables csrRead and csrWrite, and the loops that read a CSR
    with_csr = [u for u in U if any(i.kind == "csr" for i in u.insns)]
    rom_csr = [u for u in world.units if u.rom and any(i.kind == "csr" for i in u.insns)]
    P("== CSR instructions (U19: csrRead " + ", ".join(csr_name(c) for c in sorted(CSR_READ)) + "; csrWrite "
      + ", ".join(csr_name(c) for c in sorted(CSR_WRITE)) + ") ==")
    n_csr = sum(1 for u in with_csr for i in u.insns if i.kind == "csr")
    P(f"functions with a CSR instruction: {len(with_csr)} ({n_csr} instructions); candidates: {sum(1 for u in with_csr if u in ok_all)}; with a CSR blocker: "
      f"{sum(1 for u in with_csr if any(b.startswith('CSR:') for b in u.own))}; with LOOP:counter (a mark, U23d): "
      f"{sum(1 for u in U if any('LOOP:counter' in fs for fs in u.own_loops.values()))}"
      + (f"; ROM functions with one: {len(rom_csr)}, candidates {sum(1 for u in rom_csr if u in ok_all)}, with "
         f"LOOP:counter {sum(1 for u in rom_csr if any('LOOP:counter' in fs for fs in u.own_loops.values()))}"
         if rom_csr else ""))
    csrb = Counter(b for u in U for b in u.own if b.startswith("CSR:"))
    P(md_table(["blocker", "functions"], sorted(csrb.items(), key=lambda kv: (-kv[1], kv[0]))))
    P("candidates with a CSR instruction: " + ", ".join(u.name for u in with_csr if u in ok_all))
    P("")
    # family tables
    fam_first, fam_any, fam_hard = Counter(), Counter(), Counter()
    first_names, any_names = Counter(), Counter()
    for u in U:
        bs = eff[u]
        if not bs:
            continue
        fb = first_blocker(bs)
        first_names[fb] += 1
        fam_first[fb.split(":")[0]] += 1
        fam_hard[first_blocker(bs, ORDER_HARD).split(":")[0]] += 1
        for b in bs:
            any_names[b] += 1
        for f in {b.split(":")[0] for b in bs}:
            fam_any[f] += 1
    P("== blockers by family (functions) ==")
    P("first (checker order) = first in " + " > ".join(ORDER))
    P("first (hard first) = first in " + " > ".join(ORDER_HARD))
    P(md_table(["family", "first (checker order)", "first (hard first)", "any blocker"], [(f, fam_first[f], fam_hard[f], fam_any[f]) for f in ORDER]))
    P(f"blocked: {sum(1 for u in U if eff[u])}; no blocker: {sum(1 for u in U if not eff[u])}")
    P("")
    P("== blockers by name (functions; first / any) ==")
    P(md_table(["blocker", "first", "any"], [(b, first_names[b], any_names[b]) for b in sorted(any_names, key=lambda b: (-any_names[b], b))]))
    P("")
    # calls
    cs = Counter()
    for u in U:
        kinds = {c["kind"] for c in u.calls} | {("tail-" + t["kind"]) for t in u.tails}
        if not kinds:
            cs["no call"] += 1
        for k in kinds:
            cs[k] += 1
        if any(c["kind"] == "direct" for c in u.calls) and all(c["kind"] == "direct" for c in u.calls) and not u.tails:
            cs["only direct calls"] += 1
    P("== calls (functions with at least one of each kind) ==")
    P(md_table(["kind", "functions"], sorted(cs.items(), key=lambda kv: -kv[1])))
    n_ret_calls = Counter()
    for u in U:
        for c in u.calls:
            n_ret_calls[c["kind"]] += 1
        for t in u.tails:
            n_ret_calls["tail-" + t["kind"]] += 1
    P("call sites: " + ", ".join(f"{k} {v}" for k, v in sorted(n_ret_calls.items())))
    nr = sorted((u for u in U if u.noreturn), key=lambda u: u.addr)
    P(f"noreturn functions in the ELF: {len(nr)} (by name {sum(1 for u in nr if u.noreturn_why == 'name')}, by structure {sum(1 for u in nr if u.noreturn_why == 'structure')})")
    P("  by name: " + ", ".join(sorted(u.name for u in nr if u.noreturn_why == 'name')))
    P("  by structure: " + ", ".join(sorted(u.name for u in nr if u.noreturn_why == 'structure')))
    P("")
    # frame
    fs = Counter(u.frame_shape for u in U)
    P("== frame shape ==")
    P(md_table(["shape", "functions"], sorted(fs.items(), key=lambda kv: -kv[1])))
    P(f"stack address taken into a non-sp register: {sum(1 for u in U if u.addr_taken)}; escapes (passed, stored): {sum(1 for u in U if u.addr_escape)}")
    P("")
    # memory
    P("== memory (functions with at least one access of each class) ==")
    mc = Counter()
    for u in U:
        for k in u.mem:
            mc[k] += 1
        if not u.mem:
            mc["no memory access"] += 1
        elif all(k in ("arg_const", "arg_indexed", "stack_slot", "stack_addr", "stack_indexed") for k in u.mem):
            mc["only argument pointers and stack"] += 1
    P(md_table(["class", "functions"], sorted(mc.items(), key=lambda kv: -kv[1])))
    P(f"loops (a branch or jump to the same or an earlier address): {sum(1 for u in U if u.loops)}")
    P(f"backward edges into a shared tail (U16, no blocker): {sum(len(u.back_tails) for u in U)} in "
      f"{sum(1 for u in U if u.back_tails)} functions, {sum(1 for u in ok0 if u.back_tails)} of them candidates")
    P("")
    # globals (U15): the accesses at a constant address outside the window
    gl = [u for u in U if u.globals or any(b.startswith("GLOBAL:") for b in u.own)]
    P("== globals (U15: `global SYM ro|rw`, `in gp`, callees with globals) ==")
    P(f"functions with a load or store at a constant address outside the window: {len(gl)}; "
      f"all of them held by data objects (a `global` line covers them): "
      f"{sum(1 for u in gl if not any(b.startswith('GLOBAL:') for b in u.own))}")
    gb = Counter(b for u in U for b in u.own if b.startswith("GLOBAL:") or b.startswith("GP:"))
    P(md_table(["blocker", "functions"], sorted(gb.items(), key=lambda kv: -kv[1])))
    cg = [u for u in ok0 if u.globals]
    P(f"candidates that name globals: {len(cg)}; that read gp (the `.ann` needs `in gp: int(__global_pointer$)`): "
      f"{sum(1 for u in ok0 if u.uses_gp)}; that call a callee with globals: "
      f"{sum(1 for u in ok0 if any(v.globals for v in u.callee_units))}")
    P("")
    # sizes
    sz = sorted(u.size for u in sized)
    P(f"size (bytes): median {sz[len(sz) // 2]}, <=16: {sum(1 for s in sz if s <= 16)}, <=64: {sum(1 for s in sz if s <= 64)}, >256: {sum(1 for s in sz if s > 256)}")
    P("")
    # ranking: remove one group
    base = len(ok0)
    rows = []
    for title, pats in GROUPS:
        okR = app(closure(world, pats)[0])
        sole = sum(1 for u in U if u.own and all(any(fnmatch(b, p) for p in pats) for b in u.own))
        anyc = sum(1 for u in U if any(fnmatch(b, p) for b in eff[u] for p in pats))
        rows.append((title, len(okR) - base, sole, anyc))
    rows.sort(key=lambda r: (-r[1], -r[3]))
    P("== one new rule at a time (unlock = newly accepted functions, including through callees) ==")
    P(md_table(["rule", "unlock", "sole own blocker", "has the blocker (upper bound)"], rows))
    P("")
    # the same on top of a complete rule table: the arithmetic rules are cheap and every other rule needs them
    base_r = len(ok_task)
    rows2 = []
    for title, pats in GROUPS:
        if title.startswith("rule table"):
            continue
        okR = app(closure(world, ["RULE:*"] + pats)[0])
        rows2.append((title, len(okR) - base_r))
    rows2.sort(key=lambda r: -r[1])
    P(f"== one new rule on top of a complete rule table (accepted now {base_r}) ==")
    P(md_table(["rule", "unlock"], rows2))
    P("")
    # per-mnemonic
    mn = sorted((b for b in any_names if b.startswith("RULE:")), key=lambda b: -any_names[b])
    rr = []
    for b in mn:
        okR = app(closure(world, [b])[0])
        rr.append((b, any_names[b], len(okR) - base))
    P("== one missing instruction at a time ==")
    P(md_table(["instruction", "functions using it", "unlock alone"], rr))
    P("")
    # greedy: the group that adds the most, then the next on top of it (only groups that do not overlap)
    pool = [(t, pats) for t, pats in GROUPS if t in GREEDY]
    removed, cur, greedy = [], len(ok0), []
    for _ in range(len(pool)):
        best = None
        for t, pats in pool:
            okR = app(closure(world, removed + pats)[0])
            gain = len(okR) - cur
            if best is None or gain > best[0]:
                best = (gain, t, pats, len(okR))
        if best is None or best[0] <= 0:
            break
        greedy.append((best[1], best[0], best[3]))
        removed += best[2]
        cur = best[3]
        pool = [(t, pats) for t, pats in pool if t != best[1]]
    P("== greedy: the rule that adds the most, then the next on top of it ==")
    P(md_table(["add", "newly accepted", "accepted in total"], greedy))
    P("")
    # how entangled the blockers are: distinct families (all RULE:* is one) among the effective blockers
    def fams(u):
        return {("RULE" if b.startswith("RULE") else b.split(":")[0] + ":" + b.split(":")[1] if b.split(":")[0] in ("CALL", "TAIL", "GLOBAL", "MEM", "FRAME", "PROFILE", "CSR") else b.split(":")[0]) for b in eff[u]}
    dist = Counter(len(fams(u)) for u in U)
    P("== number of distinct blocker kinds per function (all RULE:* counted once) ==")
    P(md_table(["kinds", "functions"], sorted(dist.items())))
    one = Counter()
    for u in U:
        f = fams(u)
        if len(f) == 1:
            one[next(iter(f))] += 1
    P("functions with exactly one kind: " + ", ".join(f"{k} {v}" for k, v in one.most_common()))
    P("")
    if a.rom:
        rom_section(P, world, U, ok_all, ok0, ok_asm, eff, rom_stubs)
    # fixtures
    P("== fixture self-check (the classification against what the checker does with the fixtures) ==")
    # a firmware name before a ROM one
    byname = {nm: u for u in sorted(world.units, key=lambda u: not u.rom) for nm in u.names}
    byname.update({"rom:" + nm: u for u in world.units if u.rom for nm in u.names})  # U22a: `--function rom:NAME`
    bad = 0
    proved, blocked = FIXTURE_PROVED, FIXTURE_BLOCKED
    if a.rom:
        proved, blocked = FIXTURE_PROVED + FIXTURE_PROVED_ROM, {**FIXTURE_BLOCKED, **FIXTURE_BLOCKED_ROM}
    if a.elf == DEFAULT_ELF:
        good = world.stop_addrs == FIXTURE_STOPS
        bad += not good
        P(f"stops: {'abort and __assert_func of the firmware' if good else 'NOT the fixture stops: ' + str(world.stop_addrs)}")
        for nm in proved:
            u = byname.get(nm)
            good = u in ok_all and not u.stops and not u.partial
            bad += not good
            P(f"{nm}: {'candidate (proved today)' if good else 'NOT a candidate: ' + str(sorted(eff[u])) if u and u not in ok_all else 'may loop' if u and u.partial else 'may stop: ' + ', '.join(sorted(world.stop_addrs[t] for t in u.stops)) if u else 'missing'}")
        for table, what in ((FIXTURE_PROVED_STOP, "proved_may_stop"), (FIXTURE_CHECKED_STOP, "checked, never returns")):
            for nm, (names, ret) in table.items():
                u = byname.get(nm)
                got = (tuple(sorted(world.stop_addrs[t] for t in u.stops)), u.may_return) \
                    if u in ok_all and not u.partial else None
                good = got == (tuple(sorted(names)), ret)
                bad += not good
                P(f"{nm}: " + (f"candidate with stops {', '.join(names)} ({what})" if good else
                               "may loop" if u and u.partial else
                               f"NOT a candidate: {sorted(eff[u])}" if u and got is None else
                               f"stops and return {got}, not {(names, ret)}" if u else "missing"))
        loops = {**FIXTURE_PROVED_LOOP, **FIXTURE_PROVED_LOOP_ROM} if a.rom else FIXTURE_PROVED_LOOP
        for table, what in ((loops, "proved_may_loop"),
                            (FIXTURE_CHECKED_LOOP_ROM if a.rom else {}, "checked, Lean times out")):
            for nm, (heads, via, names) in table.items():
                u = byname.get(nm)
                got = None
                if u in ok_all and u.partial:
                    got = (tuple(sorted(u.own_loops)), tuple(u.partial_callees()))
                stops = sorted(world.stop_addrs[t] for t in u.stops) if u else []
                good = got == (tuple(sorted(heads)), tuple(sorted(via))) and set(stops) <= set(names)
                bad += not good
                P(f"{nm}: " + (f"candidate that may loop, loops " + ", ".join([f"{h:#x}" for h in heads]
                                                                               + [f"via {v}" for v in via])
                               + (f", stops {', '.join(stops)}" if stops else "") + f" ({what})" if good else
                               f"NOT a candidate: {sorted(eff[u])}" if u and u not in ok_all else
                               "not partial" if u and got is None else
                               f"loops, partial callees {got} and stops {stops}, not {(heads, via, names)}" if u
                               else "missing"))
        for nm in FIXTURE_SCREEN_PARTIAL_ROM if a.rom else []:
            u = byname.get(nm)
            good = bool(u and u.screen_partial and not u.screen)
            bad += not good
            P(f"{nm}: " + ("passes the --assume screen as `partial` only" if good else
                           f"screen {u.screen}, partial {u.screen_partial}" if u else "missing"))
        for nm, b in blocked.items():
            u = byname.get(nm)
            bs = (b,) if isinstance(b, str) else b
            good = bool(u and all(x in eff[u] for x in bs))
            bad += not good
            b = " and ".join(bs)
            P(f"{nm}: {'has ' + b if good else 'does NOT have ' + b + ': ' + (str(sorted(eff[u])) if u else 'missing')}")
        for nm, why in ({**FIXTURE_MODEL_ONLY, **FIXTURE_MODEL_ONLY_ROM} if a.rom else FIXTURE_MODEL_ONLY).items():
            u = byname.get(nm)
            good = u in ok_all
            bad += not good
            P(f"{nm}: {'candidate the checker refuses: ' + why if good else 'NOT a candidate (the table is stale): ' + (str(sorted(eff[u])) if u else 'missing')}")
        P("self-check: " + ("ok" if not bad else f"{bad} MISMATCHES"))
    else:
        P("(skipped: not the fixture ELF)")
    P("")
    # candidates
    cand = sorted((u for u in ok0 if u.insns), key=lambda u: (u.size, u.addr))
    trivial = [u for u in cand if len(u.insns) <= 2 and not u.mem and not u.has_call]
    real = [u for u in cand if u not in trivial]
    P(f"== candidates now: {len(cand)} functions with code, of which {len(trivial)} have at most 2 instructions and touch nothing (a `ret`, `li a0, N; ret`); {len(real)} are left ==")
    P(f"with loops: {sum(1 for u in real if u.loops)}; with calls: {sum(1 for u in real if u.has_call)}; "
      f"with argument-pointer access: {sum(1 for u in real if any(k.startswith('arg') for k in u.mem))}; "
      f"with a frame: {sum(1 for u in real if u.frame_shape == 'standard')}")
    rows = []
    for u in real[: a.smallest]:
        mem = ",".join(sorted(u.mem)) or "-"
        callees = ",".join(sorted({v.name for v in u.callee_units})) or "-"
        rows.append((u.name, f"{u.addr:#x}", u.size, len(u.insns), u.frame_shape, mem, callees, "loop" if u.loops else ""))
    P(md_table(["function", "address", "bytes", "insns", "frame", "memory", "callees", "loops"], rows))
    P("")
    P("candidates through argument pointers: " + ", ".join(u.name for u in real if any(k.startswith("arg") for k in u.mem)))
    P("candidates with calls: " + ", ".join(u.name for u in real if u.has_call))
    print("\n".join(out))
    if a.json:
        recs = []
        for u in U:
            recs.append({
                "name": u.name, "aliases": u.names[1:], "addr": u.addr, "size": u.size, "insns": len(u.insns),
                "status": status[u], "own": sorted(u.own), "effective": sorted(eff[u]),
                "first": first_blocker(eff[u]) if eff[u] else None,
                "first_hard": first_blocker(eff[u], ORDER_HARD) if eff[u] else None,
                "frame": u.frame_shape, "frame_bytes": u.frame_size, "loops": u.loops, "back_tails": len(u.back_tails),
                "mem": dict(u.mem), "calls": u.calls, "tails": u.tails, "noreturn": u.noreturn,
                "screen": u.screen, "screen_partial": u.screen_partial, "candidate_assuming": u in ok_asm,
                "stops": sorted(world.stop_addrs[t] for t in u.stops), "may_return": getattr(u, "may_return", None),
                "partial": u.partial, "loops": [[h, sorted(fs)] for h, fs in sorted(u.own_loops.items())],
                "no_exit": u.no_exit,
                "partial_callees": u.partial_callees(),
                "reasons": {b: [[pc, text] for pc, text in r] for b, r in sorted(u.reasons.items()) if r},
            })
        with open(a.json, "w") as fh:
            json.dump(recs, fh, indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
