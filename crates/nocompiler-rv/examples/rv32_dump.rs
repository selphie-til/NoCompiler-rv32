//! A tab-separated dump of every function of an RV32 ELF32 firmware image, decoded by the same
//! decoder the checker and the Lean model use (`nocompiler_rv::rv32::decode_at`). It is the input
//! of `scripts/rv32/coverage.py`; it checks and proves nothing.
//!
//! ```text
//! cargo build --release -p nocompiler-rv --example rv32_dump
//! target/release/examples/rv32_dump tests/rv32/fixtures/esp32c61.elf
//! ```
//!
//! Lines (fields separated by a tab):
//!
//! - `F name addr size status`: a function symbol (`STT_FUNC`, defined in a section). `status` is
//!   `ok` when `rv32_elf::function(elf, name)` (what `safe check --function NAME` uses) accepts
//!   it, and `err: MESSAGE` otherwise (size 0, a name used by several symbols, ...). The `I` and
//!   `X` lines that follow belong to it, read from the function's address range whatever the
//!   status.
//! - `I pc len kind op rd rs1 rs2 imm`: one instruction that decodes in RV32IMC or Zicsr. A
//!   compressed instruction is shown as its expansion (`len` 2). `kind` is `lui auipc jal jalr br ld
//!   st iop sh rop csr`. Registers are numbers; unused fields are `-`. `imm` is signed, except for
//!   `lui`, `auipc` (the 20-bit field) and `sh` (the shift amount). For `st`, `rs1` is the base and
//!   `rs2` the stored value. For `csr` (unit U19d), `op` is `csrrw csrrs csrrc csrrwi csrrsi
//!   csrrci`, `rs1` is the source register, or the 5-bit `uimm` for the forms ending in `i`, and
//!   `imm` is the CSR number (12 bits, unsigned).
//! - `X pc len lo hi`: parcels that do not decode. `len` is the length the encoding would have
//!   (2, 4, or 2 for a longer encoding, which the decoder cannot size); `lo` and `hi` are the
//!   first and second parcel in hex (`hi` is `-` for a 2-byte guess). The walk goes on after it.
//! - `R name addr size`: an absolute symbol in the ROM range `0x40000000..0x407fffff`.
//! - `O name addr size kind w x`: a symbol that is not a function (data), for naming addresses;
//!   `w` is 1 when its section has `SHF_WRITE` (what `rv32_elf::object` reports as `writable`,
//!   which decides whether `global NAME rw` is allowed for a firmware object), 0 otherwise; `x` is
//!   1 when its section has `SHF_EXECINSTR` (a ROM image's object in the mask ROM may be named by
//!   `global` only outside the code, unit U17b), 0 otherwise.
//! - `S name addr target`: an entry of a ROM image's jump table (unit U17a) that
//!   `rv32_elf::stub` accepts (what `safe check --rom` adds to a set): the symbol `name`
//!   (`__call_IMPL`, `NOTYPE` and size 0, so no `F` line) at `addr`, one `jal zero, target`.

use nocompiler_rv::elf::{Elf, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS, STT_FUNC};
use nocompiler_rv::rv32::{CsrOp, CsrSrc, Decoded, Instr, decode_at};
use nocompiler_rv::rv32_elf;

const SHN_ABS: u16 = 0xfff1;
const SHN_LORESERVE: u16 = 0xff00;

fn row(d: &Decoded, pc: u32) -> String {
    let n = |r: nocompiler_rv::rv32::Reg| r.0.to_string();
    let (kind, op, rd, rs1, rs2, imm): (&str, String, String, String, String, i64) = match d.instr {
        Instr::Lui(rd, i) => (
            "lui",
            "lui".into(),
            n(rd),
            "-".into(),
            "-".into(),
            i64::from(i.value),
        ),
        Instr::Auipc(rd, i) => (
            "auipc",
            "auipc".into(),
            n(rd),
            "-".into(),
            "-".into(),
            i64::from(i.value),
        ),
        Instr::Jal(rd, i) => (
            "jal",
            "jal".into(),
            n(rd),
            "-".into(),
            "-".into(),
            i64::from(i.signed()),
        ),
        Instr::Jalr(rd, rs1, i) => (
            "jalr",
            "jalr".into(),
            n(rd),
            n(rs1),
            "-".into(),
            i64::from(i.signed()),
        ),
        Instr::Branch(op, a, b, i) => (
            "br",
            op.mnemonic().into(),
            "-".into(),
            n(a),
            n(b),
            i64::from(i.signed()),
        ),
        Instr::Load(op, rd, rs1, i) => (
            "ld",
            op.mnemonic().into(),
            n(rd),
            n(rs1),
            "-".into(),
            i64::from(i.signed()),
        ),
        Instr::Store(op, base, val, i) => (
            "st",
            op.mnemonic().into(),
            "-".into(),
            n(base),
            n(val),
            i64::from(i.signed()),
        ),
        Instr::IOp(op, rd, rs1, i) => (
            "iop",
            op.mnemonic().into(),
            n(rd),
            n(rs1),
            "-".into(),
            i64::from(i.signed()),
        ),
        Instr::Shift(op, rd, rs1, i) => (
            "sh",
            op.mnemonic().into(),
            n(rd),
            n(rs1),
            "-".into(),
            i64::from(i.value),
        ),
        Instr::ROp(op, rd, a, b) => ("rop", op.mnemonic().into(), n(rd), n(a), n(b), 0),
        Instr::Csr(op, rd, src, c) => {
            let m = match op {
                CsrOp::Rw => "csrrw",
                CsrOp::Rs => "csrrs",
                CsrOp::Rc => "csrrc",
            };
            let (op, rs1) = match src {
                CsrSrc::Reg(r) => (m.to_string(), n(r)),
                CsrSrc::Imm(u) => (format!("{m}i"), u.value.to_string()),
            };
            ("csr", op, n(rd), rs1, "-".into(), i64::from(c.value))
        }
    };
    format!(
        "I\t{pc:#x}\t{}\t{kind}\t{op}\t{rd}\t{rs1}\t{rs2}\t{imm}",
        d.len
    )
}

/// The bytes `[addr, addr + size)` of the executable section that holds them, as parcels.
fn parcels(elf: &Elf, addr: u32, size: u32) -> Option<Vec<u16>> {
    let (a, s) = (u64::from(addr), u64::from(size));
    let sec = elf.sections.iter().find(|x| {
        x.kind == SHT_PROGBITS
            && x.flags & (SHF_ALLOC | SHF_EXECINSTR) == (SHF_ALLOC | SHF_EXECINSTR)
            && x.addr <= a
            && a + s <= x.addr + x.size
    })?;
    let off = (a - sec.addr) as usize;
    let bytes = &elf.bytes(sec)[off..off + size as usize];
    Some(
        bytes
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect(),
    )
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: rv32_dump ELF");
    let bytes = std::fs::read(&path).expect("cannot read the ELF file");
    let elf = Elf::parse(&bytes).expect("not an ELF file");
    let mut funcs: Vec<_> = elf
        .symbols
        .iter()
        .filter(|s| s.kind == STT_FUNC && s.shndx != 0 && s.shndx < SHN_LORESERVE)
        .collect();
    funcs.sort_by_key(|s| (s.value, s.name.clone()));
    for s in &funcs {
        let status = match rv32_elf::function(&bytes, &s.name) {
            Ok(_) => "ok".to_string(),
            Err(e) => format!("err: {e}"),
        };
        println!("F\t{}\t{:#x}\t{}\t{status}", s.name, s.value, s.size);
        let Some(h) = (if s.size > 0 && s.value % 2 == 0 && s.size % 2 == 0 {
            parcels(&elf, s.value as u32, s.size as u32)
        } else {
            None
        }) else {
            continue;
        };
        let mut i = 0;
        while i < h.len() {
            let pc = (s.value as u32).wrapping_add(2 * i as u32);
            match decode_at(h[i], h.get(i + 1).copied()) {
                Some(d) => {
                    println!("{}", row(&d, pc));
                    i += usize::from(d.len) / 2;
                }
                _ => {
                    let lo = u32::from(h[i]);
                    if lo & 3 != 3 {
                        println!("X\t{pc:#x}\t2\t{:04x}\t-", h[i]);
                        i += 1;
                    } else if (lo >> 2) & 7 != 7 {
                        let hi = h.get(i + 1).map_or("-".to_string(), |x| format!("{x:04x}"));
                        println!("X\t{pc:#x}\t4\t{:04x}\t{hi}", h[i]);
                        i += 2;
                    } else {
                        println!("X\t{pc:#x}\t2\t{:04x}\t-", h[i]);
                        i += 1;
                    }
                }
            }
        }
    }
    for s in &elf.symbols {
        if s.name.is_empty() {
            continue;
        }
        if s.shndx == SHN_ABS && (0x4000_0000..0x4080_0000).contains(&s.value) {
            println!("R\t{}\t{:#x}\t{}", s.name, s.value, s.size);
        } else if s.kind != STT_FUNC && s.shndx != 0 && s.shndx < SHN_LORESERVE {
            let flag = |f: u64| {
                elf.sections
                    .get(usize::from(s.shndx))
                    .is_some_and(|x| x.flags & f != 0)
            };
            println!(
                "O\t{}\t{:#x}\t{}\t{}\t{}\t{}",
                s.name,
                s.value,
                s.size,
                s.kind,
                u8::from(flag(SHF_WRITE)),
                u8::from(flag(SHF_EXECINSTR))
            );
        }
    }
    // the jump table of a ROM image (none in a firmware image)
    let Some(table) = elf
        .sections
        .iter()
        .position(|x| x.name == rv32_elf::JUMP_TABLE)
    else {
        return;
    };
    let mut entries: Vec<_> = elf
        .symbols
        .iter()
        .filter(|s| usize::from(s.shndx) == table && s.kind != STT_FUNC && !s.name.is_empty())
        .collect();
    entries.sort_by_key(|s| (s.value, s.name.clone()));
    for s in entries {
        if let Ok(st) = rv32_elf::stub(&bytes, s.value as u32) {
            println!("S\t{}\t{:#x}\t{:#x}", st.name, s.value, st.target);
        }
    }
}
