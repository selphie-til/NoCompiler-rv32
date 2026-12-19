//! A minimal little-endian ELF reader for ELFCLASS64 and ELFCLASS32: section
//! headers, section names and the symbol table. That is all the profile tooling
//! needs, and reading only that keeps the reader short enough to review against
//! the gABI.
//!
//! Both classes are read into the same structures (addresses and sizes widen to
//! `u64`); [`Elf::class`] says which one the file was. The two classes differ
//! only in where the fields sit and how wide the address, offset and size fields
//! are, and each [`Layout`] below spells that out as a table. The RV64 tooling
//! reads through [`Elf::parse64`], which rejects ELF32 as it always has.
//!
//! Every offset and size is bounds-checked; a malformed file is an error, not
//! a panic.

use std::fmt;

#[derive(Debug)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn err<T>(m: impl Into<String>) -> Result<T, Error> {
    Err(Error(m.into()))
}

pub const EM_RISCV: u16 = 243;
pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_NOBITS: u32 = 8;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;
pub const SHF_COMPRESSED: u64 = 0x800;
pub const STT_FUNC: u8 = 2;

/// `EI_CLASS`: the word size of the file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    Elf32,
    Elf64,
}

/// Where the fields this reader uses sit in each class's structures (gABI,
/// "ELF Header", "Section Header", "Symbol Table"). The fields at the same
/// offset in both classes are not listed: `e_type` at 16, `e_machine` at 18,
/// `sh_name` at 0, `sh_type` at 4, `st_name` at 0.
struct Layout {
    /// Width in bytes of Elf_Addr, Elf_Off and (in section headers) the size and
    /// flag fields.
    word: usize,
    ehdr_size: usize,
    e_entry: usize,
    e_shoff: usize,
    e_flags: usize,
    e_shentsize: usize,
    e_shnum: usize,
    e_shstrndx: usize,
    shdr_size: usize,
    sh_flags: usize,
    sh_addr: usize,
    sh_offset: usize,
    sh_size: usize,
    sh_link: usize,
    sh_addralign: usize,
    sh_entsize: usize,
    sym_size: usize,
    st_info: usize,
    st_shndx: usize,
    st_value: usize,
    st_size: usize,
}

const LAYOUT64: Layout = Layout {
    word: 8,
    ehdr_size: 64,
    e_entry: 24,
    e_shoff: 40,
    e_flags: 48,
    e_shentsize: 58,
    e_shnum: 60,
    e_shstrndx: 62,
    shdr_size: 64,
    sh_flags: 8,
    sh_addr: 16,
    sh_offset: 24,
    sh_size: 32,
    sh_link: 40,
    sh_addralign: 48,
    sh_entsize: 56,
    sym_size: 24,
    st_info: 4,
    st_shndx: 6,
    st_value: 8,
    st_size: 16,
};

const LAYOUT32: Layout = Layout {
    word: 4,
    ehdr_size: 52,
    e_entry: 24,
    e_shoff: 32,
    e_flags: 36,
    e_shentsize: 46,
    e_shnum: 48,
    e_shstrndx: 50,
    shdr_size: 40,
    sh_flags: 8,
    sh_addr: 12,
    sh_offset: 16,
    sh_size: 20,
    sh_link: 24,
    sh_addralign: 32,
    sh_entsize: 36,
    sym_size: 16,
    st_info: 12,
    st_shndx: 14,
    st_value: 4,
    st_size: 8,
};

impl Class {
    fn layout(self) -> &'static Layout {
        match self {
            Class::Elf32 => &LAYOUT32,
            Class::Elf64 => &LAYOUT64,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Section {
    pub name: String,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub entsize: u64,
    /// sh_addralign.
    pub align: u64,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    pub name: String,
    pub value: u64,
    pub size: u64,
    pub kind: u8,
    pub shndx: u16,
}

#[derive(Debug)]
pub struct Elf<'a> {
    pub data: &'a [u8],
    pub class: Class,
    /// `e_type`: `ET_REL`, `ET_EXEC`, ...
    pub e_type: u16,
    pub machine: u16,
    pub entry: u64,
    /// ELF header `e_flags`; for RISC-V, bit 0 is RVC (compressed code).
    pub flags: u32,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

fn u8_at(d: &[u8], o: usize) -> Result<u8, Error> {
    d.get(o)
        .copied()
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u16_at(d: &[u8], o: usize) -> Result<u16, Error> {
    d.get(o..o + 2)
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u32_at(d: &[u8], o: usize) -> Result<u32, Error> {
    d.get(o..o + 4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u64_at(d: &[u8], o: usize) -> Result<u64, Error> {
    d.get(o..o + 8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

/// A class-width field (4 or 8 bytes), widened to `u64`.
fn word_at(d: &[u8], o: usize, width: usize) -> Result<u64, Error> {
    if width == 4 {
        u32_at(d, o).map(u64::from)
    } else {
        u64_at(d, o)
    }
}

fn cstr(d: &[u8], o: usize) -> Result<String, Error> {
    let tail = d
        .get(o..)
        .ok_or_else(|| Error(format!("string at {o:#x} out of range")))?;
    let end = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| Error(format!("unterminated string at {o:#x}")))?;
    String::from_utf8(tail[..end].to_vec()).map_err(|_| Error(format!("non-UTF-8 name at {o:#x}")))
}

impl<'a> Elf<'a> {
    /// Reads an ELF32 or ELF64 little-endian file.
    pub fn parse(data: &'a [u8]) -> Result<Self, Error> {
        if data.len() < 20 || &data[..4] != b"\x7fELF" {
            return err("not an ELF file");
        }
        let class = match data[4] {
            1 => Class::Elf32,
            2 => Class::Elf64,
            c => return err(format!("unknown ELF class {c}")),
        };
        if data[5] != 1 {
            return err("not little-endian");
        }
        let l = class.layout();
        if data.len() < l.ehdr_size {
            return err("not an ELF file");
        }
        let e_type = u16_at(data, 16)?;
        let machine = u16_at(data, 18)?;
        let entry = word_at(data, l.e_entry, l.word)?;
        let shoff = word_at(data, l.e_shoff, l.word)? as usize;
        let flags = u32_at(data, l.e_flags)?;
        let shentsize = u16_at(data, l.e_shentsize)? as usize;
        let shnum = u16_at(data, l.e_shnum)? as usize;
        let shstrndx = u16_at(data, l.e_shstrndx)? as usize;
        if shnum > 0 && shentsize < l.shdr_size {
            return err("section header entries too small");
        }
        let mut raw = Vec::with_capacity(shnum);
        for i in 0..shnum {
            let o = shoff
                .checked_add(
                    i.checked_mul(shentsize)
                        .ok_or_else(|| Error("overflow".into()))?,
                )
                .ok_or_else(|| Error("section header offset overflows".into()))?;
            raw.push((
                u32_at(data, o)?,
                u32_at(data, o + 4)?,
                word_at(data, o + l.sh_flags, l.word)?,
                word_at(data, o + l.sh_addr, l.word)?,
                word_at(data, o + l.sh_offset, l.word)?,
                word_at(data, o + l.sh_size, l.word)?,
                u32_at(data, o + l.sh_link)?,
                word_at(data, o + l.sh_entsize, l.word)?,
                word_at(data, o + l.sh_addralign, l.word)?,
            ));
        }
        let strtab = raw.get(shstrndx).map(|r| r.4 as usize);
        let mut sections = Vec::with_capacity(shnum);
        for &(name, kind, flags, addr, offset, size, link, entsize, align) in &raw {
            let name = match strtab {
                Some(base) => cstr(data, base + name as usize)?,
                None => String::new(),
            };
            if kind != SHT_NOBITS && (offset as u128 + size as u128) > data.len() as u128 {
                return err(format!("section {name} extends past the end of the file"));
            }
            sections.push(Section {
                name,
                kind,
                flags,
                addr,
                offset,
                size,
                link,
                entsize,
                align,
            });
        }
        let mut symbols = Vec::new();
        if let Some(st) = sections.iter().find(|s| s.kind == SHT_SYMTAB) {
            let names = sections
                .get(st.link as usize)
                .ok_or_else(|| Error("symbol table has no string table".into()))?
                .offset as usize;
            let ent = if st.entsize == 0 {
                l.sym_size
            } else {
                st.entsize as usize
            };
            if ent < l.sym_size {
                return err("symbol entries too small");
            }
            for i in 0..(st.size as usize / ent) {
                let o = st.offset as usize + i * ent;
                let name = cstr(data, names + u32_at(data, o)? as usize)?;
                symbols.push(Symbol {
                    name,
                    kind: u8_at(data, o + l.st_info)? & 0xf,
                    shndx: u16_at(data, o + l.st_shndx)?,
                    value: word_at(data, o + l.st_value, l.word)?,
                    size: word_at(data, o + l.st_size, l.word)?,
                });
            }
        }
        Ok(Elf {
            data,
            class,
            e_type,
            machine,
            entry,
            flags,
            sections,
            symbols,
        })
    }

    /// Reads an ELF64 file and rejects ELF32: what [`Elf::parse`] was before it
    /// read both classes. The RV64 and AArch64 tooling goes through this.
    pub fn parse64(data: &'a [u8]) -> Result<Self, Error> {
        let e = Elf::parse(data)?;
        if e.class != Class::Elf64 {
            return err("not ELF64");
        }
        Ok(e)
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.name == name)
    }

    pub fn bytes(&self, s: &Section) -> &'a [u8] {
        if s.kind == SHT_NOBITS {
            return &[];
        }
        &self.data[s.offset as usize..(s.offset + s.size) as usize]
    }

    /// Function symbols, by address, one per address, each with its size. A
    /// function symbol of size 0 in an executable section (assembly without a
    /// `.size` directive: musl's `__set_thread_area`, `__syscall_cp_asm`) runs
    /// to the next function symbol or the end of its section, whichever is
    /// first; one with nothing after it is left out.
    pub fn functions(&self) -> Vec<Symbol> {
        let mut f: Vec<&Symbol> = self.symbols.iter().filter(|s| s.kind == STT_FUNC).collect();
        f.sort_by_key(|s| (s.value, s.name.clone()));
        // At one address, a sized symbol is preferred to an unsized one.
        f.sort_by_key(|s| (s.value, s.size == 0));
        f.dedup_by_key(|s| s.value);
        let starts: Vec<u64> = f.iter().map(|s| s.value).collect();
        f.iter()
            .enumerate()
            .filter_map(|(k, s)| {
                if s.size > 0 {
                    return Some((*s).clone());
                }
                let sec = self.sections.iter().find(|x| {
                    x.flags & SHF_EXECINSTR != 0
                        && x.kind != SHT_NOBITS
                        && s.value >= x.addr
                        && s.value < x.addr + x.size
                })?;
                let end = starts
                    .get(k + 1)
                    .copied()
                    .unwrap_or(u64::MAX)
                    .min(sec.addr + sec.size);
                (end > s.value).then(|| Symbol {
                    size: end - s.value,
                    ..(*s).clone()
                })
            })
            .collect()
    }
}
