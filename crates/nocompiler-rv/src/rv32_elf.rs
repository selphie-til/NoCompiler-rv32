//! One RV32 function of an ELF32 file, as the Lean `NoCompiler.RV32.Code` the
//! proofs use (`lean/NoCompiler/RV32/Step.lean`: a base address and the 16-bit
//! parcels from there).
//!
//! The target is a firmware image built by ESP-IDF's `riscv32-esp-elf` toolchain:
//! ELFCLASS32, little-endian, `EM_RISCV`, `ET_EXEC`, code in sections such as
//! `.flash.text` and `.iram0.text` (there is no `.text`), with 16- and 32-bit
//! instructions mixed. A relocatable object (`ET_REL`) is read the same way, with
//! the symbol value as an offset into its section and addresses starting at 0.
//!
//! What the file may say about itself is limited to what the Lean model and the
//! trust document cover. `e_flags` follows the RISC-V ELF psABI,
//! <https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-elf.adoc>,
//! section "File Header" (Processor-specific `e_flags`):
//!
//! | bit(s)     | name                         | here                         |
//! | ---------- | ---------------------------- | ---------------------------- |
//! | `0x0001`   | `EF_RISCV_RVC`               | allowed; set or not          |
//! | `0x0006`   | `EF_RISCV_FLOAT_ABI`         | must be `0` (soft float)     |
//! | `0x0008`   | `EF_RISCV_RVE`               | rejected (RV32E, `ilp32e`)   |
//! | `0x0010`   | `EF_RISCV_TSO`               | allowed (memory ordering only) |
//! | the rest   | reserved                     | rejected                     |
//!
//! `EF_RISCV_FLOAT_ABI` is `0x0` soft, `0x2` single, `0x4` double, `0x6` quad. The
//! machine model has no floating-point registers, so only the soft ABI, where
//! values travel in integer registers, describes code it can step through.
//! Whether the instructions inside are in the profile is the decoder's business,
//! not this module's.

use crate::elf::{
    Class, EM_RISCV, ET_EXEC, ET_REL, Elf, SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHF_WRITE,
    SHT_PROGBITS, STT_FUNC, Section,
};
use crate::rv32::{Decoded, decode_at};

use crate::EF_RISCV_RVC;
const EF_RISCV_FLOAT_ABI: u32 = 0x0006;
const EF_RISCV_RVE: u32 = 0x0008;
const EF_RISCV_TSO: u32 = 0x0010;
const SHN_LORESERVE: u16 = 0xff00;

/// The bytes of one function: one segment (`NoCompiler.RV32.Seg`) of a `NoCompiler.RV32.Code`.
/// [`Code::lean`] renders the image of this one segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    /// The address of the first parcel.
    pub base: u32,
    /// The function's bytes as little-endian 16-bit parcels.
    pub halves: Vec<u16>,
}

impl Code {
    /// The Lean term for the image of this code, with its type: a `NoCompiler.RV32.Code` of
    /// this one segment, e.g.
    /// `({ segs := [{ base := 0x42000000#32, halves := #[0x1141#16, ...] }] } : NoCompiler.RV32.Code)`.
    pub fn lean(&self) -> String {
        format!(
            "({{ segs := [{}] }} : NoCompiler.RV32.Code)",
            self.lean_seg()
        )
    }

    /// The Lean term of this one segment, `{ base := 0x…#32, halves := #[…] }`.
    pub fn lean_seg(&self) -> String {
        let mut s = format!("{{ base := 0x{:08x}#32, halves := #[", self.base);
        for (i, h) in self.halves.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            if i % 8 == 0 {
                s.push_str("\n    ");
            } else {
                s.push(' ');
            }
            s.push_str(&format!("0x{h:04x}#16"));
        }
        s.push_str("] }");
        s
    }

    /// The instructions from the first parcel on, each with its address, the way
    /// `Code.fetch` finds them: a 16-bit parcel with low bits other than `11` is
    /// one instruction, otherwise two parcels are. The walk ends at the end of the
    /// code, or just after the first place that does not decode (that entry has
    /// `None`; nothing after it is listed, because its length is unknown).
    pub fn instructions(&self) -> Vec<(u32, Option<Decoded>)> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.halves.len() {
            let pc = self.base.wrapping_add(2 * i as u32);
            match decode_at(self.halves[i], self.halves.get(i + 1).copied()) {
                Some(d) => {
                    i += usize::from(d.len) / 2;
                    out.push((pc, Some(d)));
                }
                None => {
                    out.push((pc, None));
                    break;
                }
            }
        }
        out
    }
}

/// An image of several functions: one segment (`NoCompiler.RV32.Seg`) for each, in the order of
/// the list. [`Image::lean`] renders the `NoCompiler.RV32.Code` the proofs use; whether the
/// segments are pairwise disjoint is decided in the generated module (`Code.Disjoint`), and
/// [`Image::disjoint`] is the same test, for the diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Image {
    pub segs: Vec<Code>,
}

impl Image {
    /// The segments' bytes as `(base, bytes)`.
    pub fn ranges(&self) -> Vec<(u64, u64)> {
        self.segs
            .iter()
            .map(|c| (u64::from(c.base), 2 * c.halves.len() as u64))
            .collect()
    }

    /// The first two segments that overlap, or the one that wraps around the address space (the
    /// same index twice), if any. The Lean `Code.Disjoint` of the generated module is the test
    /// that counts; this one lets the CLI name the pair.
    pub fn overlap(&self) -> Option<(usize, usize)> {
        let r = self.ranges();
        for (i, &(b, n)) in r.iter().enumerate() {
            if b + n > 1 << 32 {
                return Some((i, i));
            }
            for (j, &(b2, n2)) in r.iter().enumerate().skip(i + 1) {
                if !(b + n <= b2 || b2 + n2 <= b) {
                    return Some((i, j));
                }
            }
        }
        None
    }

    /// The Lean term for the image, with its type: a `NoCompiler.RV32.Code` of the segments in
    /// order.
    pub fn lean(&self) -> String {
        let segs: Vec<String> = self.segs.iter().map(Code::lean_seg).collect();
        format!(
            "({{ segs := [{}] }} : NoCompiler.RV32.Code)",
            segs.join(", ")
        )
    }
}

/// The function symbols of an ELF32 image as `(address, size, name)`: for the messages of a
/// call to a function that is not in the set. Nothing is checked about them.
pub fn function_symbols(elf_bytes: &[u8]) -> Result<Vec<(u32, u32, String)>, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    Ok(elf
        .symbols
        .iter()
        .filter(|s| {
            s.kind == STT_FUNC
                && s.shndx != 0
                && s.shndx < SHN_LORESERVE
                && s.value <= u64::from(u32::MAX)
        })
        .map(|s| (s.value as u32, s.size as u32, s.name.clone()))
        .collect())
}

/// `STT_OBJECT`: a data object (a variable, an array).
const STT_OBJECT: u8 = 1;

/// A data object of an ELF32 image, for the `global SYM ro|rw` line of an `.ann` (unit U15a).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    pub addr: u32,
    pub size: u32,
    /// The section that holds it, by name (`.dram0.bss`, `.flash.rodata`, ...).
    pub section: String,
    /// Its section has `SHF_WRITE`: a store to it is a store to RAM the program owns.
    pub writable: bool,
    /// Its section has `SHF_ALLOC` (the image loads it). The ROM image's `.data_*` sections lack it.
    pub allocated: bool,
    /// Its section has `SHF_EXECINSTR`.
    pub executable: bool,
}

/// The data object `name` of an `ET_EXEC` RV32 image: exactly one `STT_OBJECT` symbol of that
/// name, of nonzero size, defined in an allocated section that holds all of its bytes, inside the
/// 32-bit address space. Nothing about the bytes is read.
///
/// Errors: what [`function`] refuses of the file; an `ET_REL` object (its symbol values are
/// offsets, not addresses); no symbol of that name, one that is not `STT_OBJECT`, or more than one;
/// size 0; not defined in a section, or in one that is not allocated or does not hold its bytes.
pub fn object(elf_bytes: &[u8], name: &str) -> Result<Object, String> {
    let o = object_in_section(elf_bytes, name)?;
    if !o.allocated {
        return Err(format!(
            "object {name} is in section {}, which is not allocated",
            o.section
        ));
    }
    Ok(o)
}

/// [`object`] without the condition that the section is allocated (unit U17b): the ROM image's
/// `.data_*` sections have `SHF_WRITE` but not `SHF_ALLOC`, and which of its objects a `global`
/// line may name is decided by address (`nocompiler_typed::rv32::rom`), not by section flags.
pub fn object_in_section(elf_bytes: &[u8], name: &str) -> Result<Object, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    if elf.class != Class::Elf32 {
        return Err("not ELFCLASS32; RV32 code is in a 32-bit ELF file".into());
    }
    if elf.machine != EM_RISCV {
        return Err(format!(
            "e_machine {} is not RISC-V ({EM_RISCV})",
            elf.machine
        ));
    }
    if elf.e_type != ET_EXEC {
        return Err(format!(
            "e_type {} is not ET_EXEC ({ET_EXEC}); a global is named by its address in a linked image",
            elf.e_type
        ));
    }
    let named: Vec<_> = elf.symbols.iter().filter(|s| s.name == name).collect();
    let objs: Vec<_> = named.iter().filter(|s| s.kind == STT_OBJECT).collect();
    let sym = match objs.as_slice() {
        [s] => **s,
        [] => {
            return Err(match named.first() {
                None => format!("no symbol named {name}"),
                Some(s) => format!(
                    "the symbol {name} is not a data object (symbol type {}, not {STT_OBJECT})",
                    s.kind
                ),
            });
        }
        many => {
            let at: Vec<String> = many.iter().map(|s| format!("{:#x}", s.value)).collect();
            return Err(format!(
                "{} object symbols are named {name}, at {}",
                many.len(),
                at.join(", ")
            ));
        }
    };
    if sym.size == 0 {
        return Err(format!("object {name} has size 0"));
    }
    if sym.shndx == 0 || sym.shndx >= SHN_LORESERVE {
        return Err(format!(
            "object {name} is not defined in a section (section index {:#x})",
            sym.shndx
        ));
    }
    if sym.value + sym.size > 1 << 32 {
        return Err(format!(
            "object {name} does not fit in the 32-bit address space"
        ));
    }
    let sec = elf
        .sections
        .get(usize::from(sym.shndx))
        .ok_or_else(|| format!("symbol section index {} is out of range", sym.shndx))?;
    if !(sec.addr <= sym.value && sym.value + sym.size <= sec.addr + sec.size) {
        return Err(format!(
            "object {name} [{:#x}, {:#x}) is not inside its section {}",
            sym.value,
            sym.value + sym.size,
            sec.name
        ));
    }
    Ok(Object {
        addr: sym.value as u32,
        size: sym.size as u32,
        section: sec.name.clone(),
        writable: sec.flags & SHF_WRITE != 0,
        allocated: sec.flags & SHF_ALLOC != 0,
        executable: sec.flags & SHF_EXECINSTR != 0,
    })
}

/// A defined symbol of an `ET_EXEC` RV32 image, as [`defined_symbols`] lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Defined {
    pub addr: u64,
    /// `STT_OBJECT` defined in a section of the image (not absolute).
    pub object_in_section: bool,
}

/// The defined symbols named `name` (in a section or absolute), of any type and size (unit U17b):
/// for a `global` line, whether the firmware has an object of that name or only names an address
/// (the absolute symbols ESP-IDF's ROM linker scripts give the ROM's objects).
pub fn defined_symbols(elf_bytes: &[u8], name: &str) -> Result<Vec<Defined>, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    if elf.class != Class::Elf32 || elf.machine != EM_RISCV || elf.e_type != ET_EXEC {
        return Err("not an ELFCLASS32 RISC-V executable".into());
    }
    Ok(elf
        .symbols
        .iter()
        .filter(|s| s.name == name && s.shndx != 0)
        .map(|s| Defined {
            addr: s.value,
            object_in_section: s.kind == STT_OBJECT && s.shndx < SHN_LORESERVE,
        })
        .collect())
}

/// The address of the symbol `name` of an `ET_EXEC` RV32 image, whatever its type and size: exactly
/// one symbol of that name, defined (in a section or absolute). For a linker symbol such as
/// `__global_pointer$` (unit U15c), which marks an address and has no size. Nothing about the bytes
/// is read.
pub fn symbol_addr(elf_bytes: &[u8], name: &str) -> Result<u32, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    if elf.class != Class::Elf32 || elf.machine != EM_RISCV {
        return Err("not an ELFCLASS32 RISC-V file".into());
    }
    if elf.e_type != ET_EXEC {
        return Err(format!(
            "e_type {} is not ET_EXEC ({ET_EXEC}); a symbol's value is an address only in a linked image",
            elf.e_type
        ));
    }
    let named: Vec<_> = elf
        .symbols
        .iter()
        .filter(|s| s.name == name && s.shndx != 0)
        .collect();
    match named.as_slice() {
        [s] => u32::try_from(s.value)
            .map_err(|_| format!("the symbol {name} is outside the 32-bit address space")),
        [] => Err(format!("no defined symbol named {name}")),
        many => Err(format!("{} symbols are named {name}", many.len())),
    }
}

/// The section of a ROM image that holds its jump table (unit U17a): 4-byte entries, each
/// `jal zero, IMPL` to a function of the ROM's `.text`. Firmware calls a ROM function through its
/// entry, whose symbol is `__call_IMPL` (`NOTYPE`, size 0).
pub const JUMP_TABLE: &str = ".fixed.text";

/// One entry of a ROM image's jump table: the 4 bytes at its address, as a function of one
/// instruction, `jal zero, target`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stub {
    /// The symbol at the entry's address (`__call_IMPL`).
    pub name: String,
    pub code: Code,
    /// Where its `jal zero` goes.
    pub target: u32,
}

/// The jump-table entry at `addr` of the `ET_EXEC` RV32 image `elf_bytes` (unit U17a): `addr` is in
/// the section [`JUMP_TABLE`], exactly one symbol of that section is at `addr`, and the 4 bytes
/// there decode to one 32-bit `jal zero, target` (a `c.j` or anything else is refused).
pub fn stub(elf_bytes: &[u8], addr: u32) -> Result<Stub, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    if elf.class != Class::Elf32 || elf.machine != EM_RISCV || elf.e_type != ET_EXEC {
        return Err("not an ELFCLASS32 RISC-V executable".into());
    }
    let (idx, sec) = elf
        .sections
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == JUMP_TABLE)
        .ok_or_else(|| format!("the image has no {JUMP_TABLE} section"))?;
    let a = u64::from(addr);
    if !(sec.kind == SHT_PROGBITS
        && sec.flags & (SHF_ALLOC | SHF_EXECINSTR) == (SHF_ALLOC | SHF_EXECINSTR)
        && sec.flags & SHF_COMPRESSED == 0
        && sec.addr <= a
        && a + 4 <= sec.addr + sec.size)
    {
        return Err(format!(
            "{addr:#010x} is not in the jump table ({JUMP_TABLE})"
        ));
    }
    let off = usize::try_from(a - sec.addr).map_err(|e| e.to_string())?;
    let b = &elf.bytes(sec)[off..off + 4];
    let halves = vec![
        u16::from_le_bytes([b[0], b[1]]),
        u16::from_le_bytes([b[2], b[3]]),
    ];
    let target = match decode_at(halves[0], Some(halves[1])) {
        Some(Decoded {
            instr: crate::rv32::Instr::Jal(rd, off),
            len: 4,
        }) if rd.0 == 0 => addr.wrapping_add(off.signed() as u32),
        _ => {
            return Err(format!(
                "the jump-table entry at {addr:#010x} is not one 32-bit `jal zero, IMPL`"
            ));
        }
    };
    let names: Vec<&str> = elf
        .symbols
        .iter()
        .filter(|s| s.value == a && usize::from(s.shndx) == idx)
        .map(|s| s.name.as_str())
        .collect();
    let name = match names.as_slice() {
        [n] => n.to_string(),
        [] => {
            return Err(format!(
                "no symbol names the jump-table entry at {addr:#010x}"
            ));
        }
        many => {
            return Err(format!(
                "{} symbols name the jump-table entry at {addr:#010x}: {}",
                many.len(),
                many.join(", ")
            ));
        }
    };
    Ok(Stub {
        name,
        code: Code { base: addr, halves },
        target,
    })
}

/// The `e_flags` rules of the module documentation.
fn check_flags(flags: u32) -> Result<(), String> {
    match flags & EF_RISCV_FLOAT_ABI {
        0 => {}
        0x2 => {
            return Err(
                "e_flags: single-float ABI (ilp32f); only the soft-float ABI is supported".into(),
            );
        }
        0x4 => {
            return Err(
                "e_flags: double-float ABI (ilp32d); only the soft-float ABI is supported".into(),
            );
        }
        _ => return Err("e_flags: quad-float ABI; only the soft-float ABI is supported".into()),
    }
    if flags & EF_RISCV_RVE != 0 {
        return Err("e_flags: RVE (ilp32e); only the ilp32 ABI is supported".into());
    }
    let known = EF_RISCV_RVC | EF_RISCV_FLOAT_ABI | EF_RISCV_RVE | EF_RISCV_TSO;
    if flags & !known != 0 {
        return Err(format!(
            "e_flags {flags:#x} has reserved bits {:#x} set",
            flags & !known
        ));
    }
    Ok(())
}

/// The executable section that holds the bytes `[value, value + size)` of the
/// function symbol, and the offset of its first byte in that section. For
/// `ET_REL` the symbol's section is `shndx` and `value` is the offset; for
/// `ET_EXEC` it is the one allocated, executable `PROGBITS` section whose
/// address range holds the symbol's, whatever it is called.
fn holder<'e>(
    elf: &'e Elf,
    shndx: u16,
    value: u64,
    size: u64,
) -> Result<(&'e Section, u64), String> {
    let code = |s: &Section| {
        s.kind == SHT_PROGBITS
            && s.flags & (SHF_ALLOC | SHF_EXECINSTR) == (SHF_ALLOC | SHF_EXECINSTR)
    };
    let (sec, off) = if elf.e_type == ET_REL {
        let s = elf
            .sections
            .get(usize::from(shndx))
            .ok_or_else(|| format!("symbol section index {shndx} is out of range"))?;
        if !code(s) {
            return Err(format!(
                "section {} is not an allocated, executable PROGBITS section",
                s.name
            ));
        }
        if value + size > s.size {
            return Err(format!(
                "the function [{value:#x}, {:#x}) runs past the end of section {} ({:#x} bytes)",
                value + size,
                s.name,
                s.size
            ));
        }
        (s, value)
    } else {
        let holders: Vec<&Section> = elf
            .sections
            .iter()
            .filter(|s| code(s) && s.addr <= value && value + size <= s.addr + s.size)
            .collect();
        match holders.as_slice() {
            [s] => (*s, value - s.addr),
            [] => {
                return Err(format!(
                    "no allocated, executable PROGBITS section holds [{value:#x}, {:#x})",
                    value + size
                ));
            }
            many => {
                let names: Vec<&str> = many.iter().map(|s| s.name.as_str()).collect();
                return Err(format!(
                    "[{value:#x}, {:#x}) is in more than one executable section: {}",
                    value + size,
                    names.join(", ")
                ));
            }
        }
    };
    if sec.flags & SHF_COMPRESSED != 0 {
        return Err(format!("section {} is compressed", sec.name));
    }
    Ok((sec, off))
}

/// The function `name` of an RV32 ELF32 file (an `ET_EXEC` image or an `ET_REL`
/// object), as the `Code` of exactly its bytes.
///
/// Errors: not ELFCLASS32, little-endian RISC-V; `e_type` other than `ET_EXEC`
/// and `ET_REL`; `e_flags` outside the module's rules; no `STT_FUNC` symbol of
/// that name, or more than one; a symbol of size 0, odd address or odd size, or
/// not defined in a section; no executable section that holds its bytes.
pub fn function(elf_bytes: &[u8], name: &str) -> Result<Code, String> {
    let elf = Elf::parse(elf_bytes).map_err(|e| e.to_string())?;
    if elf.class != Class::Elf32 {
        return Err("not ELFCLASS32; RV32 code is in a 32-bit ELF file".into());
    }
    if elf.machine != EM_RISCV {
        return Err(format!(
            "e_machine {} is not RISC-V ({EM_RISCV})",
            elf.machine
        ));
    }
    if elf.e_type != ET_EXEC && elf.e_type != ET_REL {
        return Err(format!(
            "e_type {} is neither ET_EXEC ({ET_EXEC}) nor ET_REL ({ET_REL})",
            elf.e_type
        ));
    }
    check_flags(elf.flags)?;

    // An exact symbol always wins. Only disambiguate existing function
    // entries in linked images, never offsets into a function or section.
    let mut named: Vec<_> = elf.symbols.iter().filter(|s| s.name == name).collect();
    if named.is_empty()
        && elf.e_type == ET_EXEC
        && let Some((base, hex)) = name.rsplit_once(".at_0x")
        && hex.len() == 8
        && hex.bytes().all(|b| b.is_ascii_hexdigit())
        && let Ok(addr) = u32::from_str_radix(hex, 16)
    {
        named = elf
            .symbols
            .iter()
            .filter(|s| s.name == base && s.value == u64::from(addr))
            .collect();
    }

    let funcs: Vec<_> = named.iter().filter(|s| s.kind == STT_FUNC).collect();
    let sym = match funcs.as_slice() {
        [s] => **s,
        [] => {
            return Err(match named.first() {
                None => format!("no symbol named {name}"),
                Some(s) => format!(
                    "the symbol {name} is not a function (symbol type {}, not {STT_FUNC})",
                    s.kind
                ),
            });
        }
        many => {
            let at: Vec<String> = many.iter().map(|s| format!("{:#x}", s.value)).collect();
            return Err(format!(
                "{} function symbols are named {name}, at {}",
                many.len(),
                at.join(", ")
            ));
        }
    };
    if sym.size == 0 {
        return Err(format!("function {name} has size 0"));
    }
    if sym.value % 2 != 0 || sym.size % 2 != 0 {
        return Err(format!(
            "function {name} (address {:#x}, size {}) is not a whole number of 16-bit parcels",
            sym.value, sym.size
        ));
    }
    if sym.shndx == 0 || sym.shndx >= SHN_LORESERVE {
        return Err(format!(
            "function {name} is not defined in a section (section index {:#x})",
            sym.shndx
        ));
    }
    if sym.value + sym.size > 1 << 32 {
        return Err(format!(
            "function {name} does not fit in the 32-bit address space"
        ));
    }
    let (sec, off) = holder(&elf, sym.shndx, sym.value, sym.size)?;
    let start = usize::try_from(off).map_err(|e| e.to_string())?;
    let bytes = &elf.bytes(sec)[start..start + sym.size as usize];
    Ok(Code {
        base: sym.value as u32,
        halves: bytes
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect(),
    })
}
