//! The ELF reader reads ELFCLASS32 and ELFCLASS64 into the same structures, and
//! `Elf::parse64`, which the RV64 tooling uses, still refuses ELF32.

mod elfbuild;

use elfbuild::{AX, PROGBITS, Sec, Sym};
use nocompiler_rv::elf::{Class, EM_RISCV, ET_EXEC, Elf, STT_FUNC};

fn file(wide: bool) -> Vec<u8> {
    let secs = [
        Sec {
            name: ".flash.text",
            kind: PROGBITS,
            flags: AX,
            addr: 0x4200_0000,
            data: (0..40).collect(),
        },
        Sec {
            name: ".iram0.text",
            kind: PROGBITS,
            flags: AX,
            addr: 0x4080_0000,
            data: (40..60).collect(),
        },
    ];
    let syms = [
        Sym {
            name: "alpha",
            value: 0x4200_0000,
            size: 24,
            kind: STT_FUNC,
            shndx: 1,
        },
        Sym {
            name: "beta",
            value: 0x4080_0004,
            size: 16,
            kind: STT_FUNC,
            shndx: 2,
        },
        Sym {
            name: "data",
            value: 0x4200_0018,
            size: 3,
            kind: 1,
            shndx: 1,
        },
    ];
    elfbuild::build(wide, ET_EXEC, EM_RISCV, 0x1, &secs, &syms)
}

#[test]
fn both_classes_read_to_the_same_structures() {
    let (b32, b64) = (file(false), file(true));
    let (e32, e64) = (Elf::parse(&b32).unwrap(), Elf::parse(&b64).unwrap());
    assert_eq!(e32.class, Class::Elf32);
    assert_eq!(e64.class, Class::Elf64);
    assert_eq!((e32.e_type, e32.machine, e32.flags), (ET_EXEC, EM_RISCV, 1));
    assert_eq!(
        (e32.e_type, e32.machine, e32.flags),
        (e64.e_type, e64.machine, e64.flags)
    );
    let names: Vec<&str> = e32.sections.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "",
            ".flash.text",
            ".iram0.text",
            ".shstrtab",
            ".symtab",
            ".strtab"
        ]
    );
    for (a, b) in e32.sections.iter().zip(&e64.sections) {
        assert_eq!(
            (&a.name, a.kind, a.flags, a.addr),
            (&b.name, b.kind, b.flags, b.addr)
        );
        if a.name != ".symtab" {
            assert_eq!(a.size, b.size, "{}", a.name);
        }
    }
    // A symbol is 16 bytes in ELF32 and 24 in ELF64.
    assert_eq!((e32.sections[4].entsize, e64.sections[4].entsize), (16, 24));
    assert_eq!(e32.bytes(&e32.sections[1]), (0..40).collect::<Vec<u8>>());
    assert_eq!(e32.bytes(&e32.sections[2]), (40..60).collect::<Vec<u8>>());
    let s = |e: &Elf| -> Vec<(String, u64, u64, u8, u16)> {
        e.symbols
            .iter()
            .map(|s| (s.name.clone(), s.value, s.size, s.kind, s.shndx))
            .collect()
    };
    assert_eq!(s(&e32), s(&e64));
    assert_eq!(
        s(&e32),
        [
            ("".to_string(), 0, 0, 0, 0),
            ("alpha".to_string(), 0x4200_0000, 24, STT_FUNC, 1),
            ("beta".to_string(), 0x4080_0004, 16, STT_FUNC, 2),
            ("data".to_string(), 0x4200_0018, 3, 1, 1),
        ]
    );
    // `functions()` is class-independent too.
    let f = |e: &Elf| {
        e.functions()
            .into_iter()
            .map(|s| (s.name, s.value, s.size))
            .collect::<Vec<_>>()
    };
    assert_eq!(f(&e32), f(&e64));
    assert_eq!(f(&e32).len(), 2);
}

#[test]
fn parse64_refuses_elf32() {
    let e = Elf::parse64(&file(false)).unwrap_err();
    assert_eq!(e.to_string(), "not ELF64");
    assert!(Elf::parse64(&file(true)).is_ok());
    // The RV64 `.text` loader goes through it, and still refuses the file.
    assert!(matches!(nocompiler_rv::Text::of_elf(&file(false)), Err(e) if e.contains("not ELF64")));
}

#[test]
fn a_damaged_file_is_an_error_not_a_panic() {
    for wide in [false, true] {
        let good = file(wide);
        for n in 0..good.len() {
            let _ = Elf::parse(&good[..n]);
        }
        // Every single byte set to 0xff, in turn.
        for i in 0..good.len() {
            let mut bad = good.clone();
            bad[i] = 0xff;
            let _ = Elf::parse(&bad);
        }
    }
}
