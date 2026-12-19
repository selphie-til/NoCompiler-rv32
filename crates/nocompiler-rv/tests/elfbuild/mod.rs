//! A tiny writer of little-endian ELF files, for tests that need a file shape
//! no compiler is at hand to make (an `ET_EXEC` image at flash and IRAM
//! addresses, a function of odd size, two functions of one name). It is written
//! from the gABI's structure layouts, independently of the reader's tables.
#![allow(dead_code)]

pub struct Sec {
    pub name: &'static str,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub data: Vec<u8>,
}

pub struct Sym {
    pub name: &'static str,
    pub value: u64,
    pub size: u64,
    /// The `STT_*` type (the binding is always global).
    pub kind: u8,
    /// Index into the file's section table: 1 is the first of `secs`.
    pub shndx: u16,
}

pub const PROGBITS: u32 = 1;
pub const AX: u64 = 6;
pub const A: u64 = 2;

/// One section header and its contents, before the file layout is known.
struct Hdr {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    data: Vec<u8>,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

struct W {
    b: Vec<u8>,
    wide: bool,
}

impl W {
    fn u8(&mut self, v: u8) {
        self.b.push(v);
    }
    fn u16(&mut self, v: u16) {
        self.b.extend(v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.b.extend(v.to_le_bytes());
    }
    /// An Elf_Addr, Elf_Off or size field: 4 bytes in ELF32, 8 in ELF64.
    fn word(&mut self, v: u64) {
        if self.wide {
            self.b.extend(v.to_le_bytes());
        } else {
            self.u32(u32::try_from(v).unwrap());
        }
    }
}

/// An ELF file with the given sections (section 0 is the null section, `secs`
/// start at 1, then `.shstrtab`, `.symtab` and `.strtab`) and symbols.
pub fn build(
    wide: bool,
    e_type: u16,
    machine: u16,
    e_flags: u32,
    secs: &[Sec],
    syms: &[Sym],
) -> Vec<u8> {
    let ehsize = if wide { 64 } else { 52 };
    let shentsize = if wide { 64 } else { 40 };
    let symsize = if wide { 24 } else { 16 };

    let mut shstr = vec![0u8];
    let name_at = |s: &str, tab: &mut Vec<u8>| {
        let o = tab.len() as u32;
        tab.extend(s.as_bytes());
        tab.push(0);
        o
    };
    let mut headers: Vec<Hdr> = Vec::new();
    for s in secs {
        headers.push(Hdr {
            name: name_at(s.name, &mut shstr),
            kind: s.kind,
            flags: s.flags,
            addr: s.addr,
            data: s.data.clone(),
            link: 0,
            info: 0,
            align: 2,
            entsize: 0,
        });
    }
    let mut strtab = vec![0u8];
    let mut symtab = vec![0u8; symsize];
    for s in syms {
        let n = name_at(s.name, &mut strtab);
        let mut w = W { b: vec![], wide };
        w.u32(n);
        if wide {
            w.u8(1 << 4 | s.kind);
            w.u8(0);
            w.u16(s.shndx);
            w.word(s.value);
            w.word(s.size);
        } else {
            w.word(s.value);
            w.word(s.size);
            w.u8(1 << 4 | s.kind);
            w.u8(0);
            w.u16(s.shndx);
        }
        symtab.extend(w.b);
    }
    let strtab_idx = secs.len() as u32 + 3;
    let special = |name: u32, kind, data, link, info, align, entsize| Hdr {
        name,
        kind,
        flags: 0,
        addr: 0,
        data,
        link,
        info,
        align,
        entsize,
    };
    let shstrndx = secs.len() + 1;
    let n = name_at(".shstrtab", &mut shstr);
    headers.push(special(n, 3, vec![], 0, 0, 1, 0));
    let n = name_at(".symtab", &mut shstr);
    headers.push(special(n, 2, symtab, strtab_idx, 1, 4, symsize as u64));
    let n = name_at(".strtab", &mut shstr);
    headers.push(special(n, 3, strtab, 0, 0, 1, 0));
    headers[shstrndx - 1].data = shstr;

    // Contents after the header, each 4-aligned, then the section header table.
    let mut body: Vec<u8> = Vec::new();
    let mut offsets = Vec::new();
    for h in &headers {
        while (ehsize + body.len()) % 4 != 0 {
            body.push(0);
        }
        offsets.push((ehsize + body.len()) as u64);
        body.extend(&h.data);
    }
    while (ehsize + body.len()) % 4 != 0 {
        body.push(0);
    }
    let shoff = (ehsize + body.len()) as u64;

    let mut w = W { b: vec![], wide };
    w.b.extend(b"\x7fELF");
    w.u8(if wide { 2 } else { 1 });
    w.u8(1); // little-endian
    w.u8(1); // EV_CURRENT
    w.b.extend([0u8; 9]);
    w.u16(e_type);
    w.u16(machine);
    w.u32(1);
    w.word(0); // e_entry
    w.word(0); // e_phoff
    w.word(shoff);
    w.u32(e_flags);
    w.u16(ehsize as u16);
    w.u16(0); // e_phentsize
    w.u16(0); // e_phnum
    w.u16(shentsize as u16);
    w.u16(headers.len() as u16 + 1);
    w.u16(shstrndx as u16);
    assert_eq!(w.b.len(), ehsize);
    w.b.extend(&body);
    w.b.extend(vec![0u8; shentsize]); // the null section
    for (h, off) in headers.iter().zip(offsets) {
        w.u32(h.name);
        w.u32(h.kind);
        w.word(h.flags);
        w.word(h.addr);
        w.word(off);
        w.word(h.data.len() as u64);
        w.u32(h.link);
        w.u32(h.info);
        w.word(h.align);
        w.word(h.entsize);
    }
    w.b
}
