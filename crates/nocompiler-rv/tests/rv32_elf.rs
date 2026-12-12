//! `nocompiler_rv::rv32_elf::function`: one RV32 function out of an ELF32 file.
//!
//! Object files come from clang (`--target=riscv32-unknown-elf -march=rv32imc`),
//! with functions in `.flash.text` and `.iram0.text` the way ESP-IDF places code.
//! Their bytes and instruction boundaries are compared with `llvm-objdump`'s. A
//! linked `ET_EXEC` shape, which is what firmware is, is built by `elfbuild` from
//! those same bytes at flash and IRAM addresses. The Lean rendering is checked by
//! Lean itself, through `lake env lean` from `lean/` (after `lake build NoCompiler.RV32.Step`).
//!
//! The tests that only need clang and llvm-objdump do not skip: if one is missing they fail.
//! The tests that also run Lean print `SKIPPED rv32 ...` and pass without `lake`, unless
//! NOCOMPILER_REQUIRE_RV32_ORACLES=1 (tests/common). CLANG, LLVM_OBJDUMP and LAKE override
//! the commands.

mod common;
mod elfbuild;

use common::tool;
use elfbuild::{A, AX, PROGBITS, Sec, Sym};
use nocompiler_rv::elf::{EM_RISCV, ET_EXEC, ET_REL, Elf, STT_FUNC};
use nocompiler_rv::rv32_elf::{Code, Image, function, function_symbols};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

const C_SOURCE: &str = r#"
extern int ext(int);
__attribute__((section(".flash.text"))) int sum_flash(const int *p, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += p[i] * 3;
    return s / 7 + ext(s);
}
__attribute__((section(".iram0.text"))) unsigned mix_iram(unsigned a, unsigned b) {
    return (a ^ (b << 3)) % 11 + (a >> 2);
}
__attribute__((section(".flash.text"))) char first(const char *s) { return s[0]; }
"#;

fn need(var: &str, name: &str) -> String {
    tool(
        var,
        &[
            name,
            &format!("{name}-20"),
            &format!("{name}-19"),
            &format!("{name}-18"),
        ],
    )
    .unwrap_or_else(|| panic!("`{name}` not found (set {var}); this test does not skip without it"))
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nocompiler-rv32-elf-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Compiles `C_SOURCE` with the given `-march`/`-mabi` and returns the object.
fn compile(tag: &str, march: &str, mabi: &str) -> Vec<u8> {
    let clang = need("CLANG", "clang");
    let dir = scratch(tag);
    let src = dir.join("t.c");
    let obj = dir.join("t.o");
    std::fs::write(&src, C_SOURCE).unwrap();
    let out = Command::new(&clang)
        .args(["--target=riscv32-unknown-elf", "-O1", "-mno-relax", "-c"])
        .arg(format!("-march={march}"))
        .arg(format!("-mabi={mabi}"))
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "clang failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::read(&obj).unwrap()
}

/// The default object: `rv32imc`, `ilp32`.
fn object() -> &'static [u8] {
    static OBJ: OnceLock<Vec<u8>> = OnceLock::new();
    OBJ.get_or_init(|| compile("imc", "rv32imc", "ilp32"))
}

/// What `llvm-objdump -d` says about one function of an object: each
/// instruction's address and its bytes in memory order. Older llvm-objdump
/// prints a RISC-V instruction's bytes one by one (`41 11`), newer ones as the
/// instruction value (`1141`, `00b05f63`); both are read.
fn objdump(sym: &str) -> Vec<(u32, Vec<u8>)> {
    let objdump = need("LLVM_OBJDUMP", "llvm-objdump");
    let dir = scratch("objdump");
    let path = dir.join(format!("{sym}.o"));
    std::fs::write(&path, object()).unwrap();
    let out = Command::new(objdump)
        .arg("-d")
        .arg(format!("--disassemble-symbols={sym}"))
        .arg(&path)
        .output()
        .unwrap();
    assert!(out.status.success());
    let text = String::from_utf8(out.stdout).unwrap();
    let mut insns = Vec::new();
    for l in text.lines() {
        // "       6: 00b05f63     \tblez\ta1, 0x24 <sum_flash+0x24>"
        let Some((addr, rest)) = l.trim_start().split_once(':') else {
            continue;
        };
        let Ok(addr) = u32::from_str_radix(addr, 16) else {
            continue;
        };
        let raw = rest.split('\t').next().unwrap_or("");
        let mut bytes = Vec::new();
        for tok in raw.split_whitespace() {
            assert!(
                tok.len() % 2 == 0 && tok.chars().all(|c| c.is_ascii_hexdigit()),
                "{l}"
            );
            let b: Vec<u8> = (0..tok.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&tok[i..i + 2], 16).unwrap())
                .collect();
            // One byte per token, or a value written most significant byte first.
            if b.len() == 1 {
                bytes.extend(b);
            } else {
                bytes.extend(b.iter().rev());
            }
        }
        if !bytes.is_empty() {
            insns.push((addr, bytes));
        }
    }
    assert!(!insns.is_empty(), "no instructions for {sym}:\n{text}");
    insns
}

#[test]
fn objects_agree_with_llvm_objdump() {
    for (sym, section) in [
        ("sum_flash", ".flash.text"),
        ("mix_iram", ".iram0.text"),
        ("first", ".flash.text"),
    ] {
        let code = function(object(), sym).unwrap_or_else(|e| panic!("{sym}: {e}"));
        let want = objdump(sym);
        // The same instruction boundaries, and the same bytes, as objdump.
        let got = code.instructions();
        assert_eq!(got.len(), want.len(), "{sym}: instruction count");
        let mut parcel = 0usize;
        for ((pc, d), (addr, enc)) in got.iter().zip(&want) {
            assert_eq!(pc, addr, "{sym}: instruction address");
            let d = d.unwrap_or_else(|| panic!("{sym}: {pc:#x} does not decode"));
            assert_eq!(
                usize::from(d.len),
                enc.len(),
                "{sym}: length at {pc:#x} ({enc:02x?})"
            );
            let ours: Vec<u8> = code.halves[parcel..parcel + usize::from(d.len) / 2]
                .iter()
                .flat_map(|h| h.to_le_bytes())
                .collect();
            assert_eq!(&ours, enc, "{sym}: bytes at {pc:#x}");
            parcel += usize::from(d.len) / 2;
        }
        assert_eq!(
            parcel,
            code.halves.len(),
            "{sym}: instructions cover all parcels"
        );
        // The range is the symbol's: from its address on, and nothing more.
        let obj = Elf::parse(object()).unwrap();
        let s = obj.symbols.iter().find(|s| s.name == sym).unwrap();
        assert_eq!(u64::from(code.base), s.value);
        assert_eq!(2 * code.halves.len() as u64, s.size);
        assert_eq!(obj.sections[usize::from(s.shndx)].name, section);
    }
    // A function that is not the first in its section starts at its offset there.
    assert!(function(object(), "first").unwrap().base > 0);
}

/// An `ET_EXEC` image in the shape of ESP-IDF firmware: the two code sections
/// of the object at flash and IRAM addresses, a data section, a decoy, symbols
/// at their final addresses.
fn image() -> (Vec<u8>, u64, u64) {
    const FLASH: u64 = 0x4200_0000;
    const IRAM: u64 = 0x4080_0000;
    let obj = Elf::parse(object()).unwrap();
    let sec = |name: &str| obj.bytes(obj.section(name).unwrap()).to_vec();
    let sym = |name: &str| obj.symbols.iter().find(|s| s.name == name).unwrap().clone();
    let (flash, iram) = (sec(".flash.text"), sec(".iram0.text"));
    let at = |name: &'static str, base: u64, shndx: u16| {
        let s = sym(name);
        Sym {
            name,
            value: base + s.value,
            size: s.size,
            kind: STT_FUNC,
            shndx,
        }
    };
    let secs = [
        Sec {
            name: ".rodata_desc",
            kind: PROGBITS,
            flags: A,
            addr: 0x3c00_0000,
            data: vec![0x13; 16],
        },
        // An executable section that is not called .text, and one that is, which
        // holds something else.
        Sec {
            name: ".flash.text",
            kind: PROGBITS,
            flags: AX,
            addr: FLASH,
            data: flash,
        },
        Sec {
            name: ".iram0.text",
            kind: PROGBITS,
            flags: AX,
            addr: IRAM,
            data: iram,
        },
        Sec {
            name: ".text",
            kind: PROGBITS,
            flags: AX,
            addr: 0x5000_0000,
            data: vec![0x01, 0x00],
        },
    ];
    let syms = [
        at("sum_flash", FLASH, 2),
        at("first", FLASH, 2),
        at("mix_iram", IRAM, 3),
    ];
    (build_exec(&secs, &syms, 0), FLASH, IRAM)
}

fn build_exec(secs: &[Sec], syms: &[Sym], flags: u32) -> Vec<u8> {
    elfbuild::build(false, ET_EXEC, EM_RISCV, flags, secs, syms)
}

#[test]
fn linked_image_gives_the_same_code_at_its_address() {
    let (img, flash, iram) = image();
    for (sym, base) in [("sum_flash", flash), ("first", flash), ("mix_iram", iram)] {
        let from_obj = function(object(), sym).unwrap();
        let from_img = function(&img, sym).unwrap();
        assert_eq!(from_img.halves, from_obj.halves, "{sym}");
        assert_eq!(
            u64::from(from_img.base),
            base + u64::from(from_obj.base),
            "{sym}"
        );
        assert_eq!(from_img.instructions().len(), from_obj.instructions().len());
    }
}

#[test]
fn rendering_is_a_lean_term() {
    let c = Code {
        base: 0x4200_0010,
        halves: vec![0x1141, 0xc606, 0x0013, 0x0000],
    };
    assert_eq!(
        c.lean(),
        "({ segs := [{ base := 0x42000010#32, halves := #[\n    0x1141#16, 0xc606#16, 0x0013#16, 0x0000#16] }] } : NoCompiler.RV32.Code)"
    );
    let empty = Code {
        base: 0,
        halves: vec![],
    };
    assert_eq!(
        empty.lean(),
        "({ segs := [{ base := 0x00000000#32, halves := #[] }] } : NoCompiler.RV32.Code)"
    );
}

/// Runs a Lean file with `lake env lean` from `lean/` (build `NoCompiler.RV32.Step` first) and
/// returns its output.
fn lean_eval(lake: &str, file: &std::path::Path) -> String {
    let out = Command::new(lake)
        .args(["env", "lean"])
        .arg(file)
        .current_dir(common::root().join("lean"))
        .output()
        .unwrap_or_else(|e| panic!("cannot run `{lake}` (set LAKE): {e}"));
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        out.status.success(),
        "lean rejected the file ({}; build NoCompiler.RV32.Step with lake first):\n{stdout}{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    stdout
}

/// Lean accepts `code.lean()` (an image of one segment) and `Code.fetch` finds, at every instruction address Rust
/// decoded, an instruction of the length Rust says (and the halves are the ones given).
fn lean_fetches_what_rust_decodes(lake: &str, tag: &str, code: &Code) {
    let insns = code.instructions();
    assert!(
        insns.len() > 5 && insns.iter().all(|(_, d)| d.is_some()),
        "{tag}"
    );
    let pcs: Vec<String> = insns.iter().map(|(pc, _)| pc.to_string()).collect();
    let lens: Vec<String> = insns
        .iter()
        .map(|(_, d)| format!("(some {})", d.unwrap().len))
        .collect();
    let dir = scratch(&format!("lean-{tag}"));
    let file = dir.join("Code.lean");
    std::fs::write(
        &file,
        format!(
            "import NoCompiler.RV32.Step\nopen NoCompiler.RV32\n\n\
             def c : Code := {}\n\n\
             #eval IO.println (toString c.segs.length)\n\
             #eval IO.println (toString (c.segs.map (·.base.toNat)))\n\
             #eval IO.println (toString (c.segs.map fun g => g.halves.toList.map (·.toNat)))\n\
             #eval IO.println (toString ([{}].map fun pc => (c.fetch (BitVec.ofNat 32 pc)).map (·.len)))\n",
            code.lean(),
            pcs.join(", ")
        ),
    )
    .unwrap();
    let stdout = lean_eval(lake, &file);
    let halves: Vec<u32> = code.halves.iter().map(|&h| u32::from(h)).collect();
    let answers: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    assert_eq!(
        answers,
        [
            "1".to_string(),
            format!("[{}]", code.base),
            format!("[{halves:?}]"),
            format!("[{}]", lens.join(", ")),
        ],
        "what Lean evaluated for {tag}"
    );
}

#[test]
fn lean_accepts_the_rendering_and_fetches_what_rust_decodes() {
    let Some(lake) =
        common::lake_or_skip("lean_accepts_the_rendering_and_fetches_what_rust_decodes")
    else {
        return;
    };
    let (img, _, _) = image();
    let code = function(&img, "sum_flash").unwrap();
    assert!(code.instructions().len() > 10);
    lean_fetches_what_rust_decodes(&lake, "sum_flash", &code);
}

// --- The committed ESP-IDF firmware fixture ----------------------------------

const FIXTURE_FUNCTIONS: [&str; 3] = ["nc_sum", "nc_qmul", "nc_pixel_index"];

fn fixture_elf() -> Vec<u8> {
    let p = common::root().join("tests/rv32/fixtures/esp32c61.elf");
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// What GNU objdump (the ESP-IDF toolchain's own) recorded in `esp32c61.txt` for `name`: each
/// instruction's address, length in bytes, and encoding as the value objdump prints (a 16-bit
/// parcel, or a 32-bit word), in order.
fn recorded_objdump(name: &str) -> Vec<(u32, u8, u32)> {
    let p = common::root().join("tests/rv32/fixtures/esp32c61.txt");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let header = format!("== objdump -M no-aliases --disassemble={name} ==");
    let mut in_section = false;
    let mut out = Vec::new();
    for l in text.lines() {
        if l.starts_with("== ") {
            in_section = l == header;
            continue;
        }
        if !in_section {
            continue;
        }
        // "42006254:\t4781                \tc.li\ta5,0"; "<nc_sum>:" lines have no tab.
        let mut cols = l.split('\t');
        let (Some(addr), Some(enc), Some(_mnemonic)) = (cols.next(), cols.next(), cols.next())
        else {
            continue;
        };
        let (Some(addr), enc) = (addr.strip_suffix(':'), enc.trim()) else {
            continue;
        };
        let (Ok(addr), Ok(value)) = (u32::from_str_radix(addr, 16), u32::from_str_radix(enc, 16))
        else {
            continue;
        };
        assert!(enc.len() == 4 || enc.len() == 8, "{l}");
        out.push((addr, (enc.len() / 2) as u8, value));
    }
    assert!(
        !out.is_empty(),
        "no objdump lines for {name} in esp32c61.txt"
    );
    out
}

/// The instruction counts the recorded `== gate ==` section states.
fn recorded_gate_count(name: &str) -> usize {
    let p = common::root().join("tests/rv32/fixtures/esp32c61.txt");
    let text = std::fs::read_to_string(p).unwrap();
    let prefix = format!("{name}: ");
    let line = text
        .lines()
        .rev()
        .find(|l| l.starts_with(&prefix) && l.contains(" instructions"))
        .unwrap_or_else(|| panic!("no gate line for {name}"));
    line[prefix.len()..]
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn fixture_functions_match_the_toolchains_disassembly() {
    let elf = fixture_elf();
    for name in FIXTURE_FUNCTIONS {
        let code = function(&elf, name).unwrap_or_else(|e| panic!("{name}: {e}"));
        // Where ESP-IDF puts code: flash-mapped `.flash.text`, or IRAM.
        let region = match name {
            "nc_pixel_index" => code.base >> 20 == 0x408,
            _ => code.base >> 24 == 0x42,
        };
        assert!(region, "{name} is at {:#x}", code.base);

        let mine = code.instructions();
        let want = recorded_objdump(name);
        assert_eq!(want.len(), recorded_gate_count(name), "{name}: gate count");
        assert!(
            mine.iter().all(|(_, d)| d.is_some()),
            "{name}: an instruction does not decode: {mine:?}"
        );
        assert_eq!(mine.len(), want.len(), "{name}: instruction count");
        let mut end = code.base;
        for ((pc, d), (addr, len, value)) in mine.iter().zip(&want) {
            let d = d.unwrap();
            assert_eq!(pc, addr, "{name}: address");
            assert_eq!(d.len, *len, "{name} {pc:#x}: length");
            let i = ((pc - code.base) / 2) as usize;
            let enc = if d.len == 2 {
                u32::from(code.halves[i])
            } else {
                u32::from(code.halves[i]) | u32::from(code.halves[i + 1]) << 16
            };
            assert_eq!(enc, *value, "{name} {pc:#x}: encoding");
            end = pc + u32::from(d.len);
        }
        // The symbol's bytes are exactly those instructions.
        assert_eq!(
            end,
            code.base + 2 * code.halves.len() as u32,
            "{name}: size"
        );
        assert!(
            mine.iter().any(|(_, d)| d.unwrap().len == 2)
                && mine.iter().any(|(_, d)| d.unwrap().len == 4),
            "{name}: expected both 16- and 32-bit instructions"
        );
    }
}

#[test]
fn lean_fetches_what_rust_decodes_in_the_firmware_fixture() {
    let Some(lake) = common::lake_or_skip("lean_fetches_what_rust_decodes_in_the_firmware_fixture")
    else {
        return;
    };
    let elf = fixture_elf();
    for name in FIXTURE_FUNCTIONS {
        let code = function(&elf, name).unwrap();
        lean_fetches_what_rust_decodes(&lake, name, &code);
    }
}

/// An image of several functions (U9b-3): one segment each, in order; the segments that overlap,
/// or wrap around the address space, are named.
#[test]
fn an_image_is_a_list_of_segments() {
    let seg = |base: u32, n: usize| Code {
        base,
        halves: vec![0x8082; n],
    };
    let image = Image {
        segs: vec![seg(0x4200_0010, 2), seg(0x4080_0000, 1)],
    };
    assert_eq!(
        image.lean(),
        "({ segs := [{ base := 0x42000010#32, halves := #[\n    0x8082#16, 0x8082#16] }, { base := 0x40800000#32, halves := #[\n    0x8082#16] }] } : NoCompiler.RV32.Code)"
    );
    assert_eq!(image.ranges(), vec![(0x4200_0010, 4), (0x4080_0000, 2)]);
    assert_eq!(image.overlap(), None);
    // touching is apart; one byte over is not
    let touching = Image {
        segs: vec![seg(0x1000, 2), seg(0x1004, 1)],
    };
    assert_eq!(touching.overlap(), None);
    let over = Image {
        segs: vec![seg(0x1000, 2), seg(0x2000, 1), seg(0x1002, 1)],
    };
    assert_eq!(over.overlap(), Some((0, 2)));
    let wrap = Image {
        segs: vec![seg(0xffff_fffe, 2)],
    };
    assert_eq!(wrap.overlap(), Some((0, 0)));
}

#[test]
fn function_symbols_list_the_functions_with_their_addresses() {
    let syms = function_symbols(&fixture_elf()).unwrap();
    for (name, addr, size) in [
        ("realtime_getres", 0x4200_589c, 38),
        ("esp_system_get_time_resolution", 0x4080_02c4, 6),
    ] {
        assert!(
            syms.contains(&(addr, size, name.to_string())),
            "{name}: not in the list"
        );
    }
}

/// Lean accepts the image of two functions in different regions (flash and IRAM) and `Code.fetch`
/// finds an instruction of the length Rust says at every address of both.
#[test]
fn lean_fetches_from_both_segments_of_an_image() {
    let Some(lake) = common::lake_or_skip("lean_fetches_from_both_segments_of_an_image") else {
        return;
    };
    let elf = fixture_elf();
    let codes = [
        function(&elf, "realtime_getres").unwrap(),
        function(&elf, "esp_system_get_time_resolution").unwrap(),
    ];
    let image = Image {
        segs: codes.to_vec(),
    };
    let mut pcs = Vec::new();
    let mut lens = Vec::new();
    for c in &codes {
        for (pc, d) in c.instructions() {
            pcs.push(pc.to_string());
            lens.push(format!("(some {})", d.unwrap().len));
        }
    }
    let dir = scratch("lean-image");
    let file = dir.join("Image.lean");
    std::fs::write(
        &file,
        format!(
            "import NoCompiler.RV32.Step\nopen NoCompiler.RV32\n\n\
             def c : Code := {}\n\n\
             #eval IO.println (toString (c.segs.map (·.base.toNat)))\n\
             #eval IO.println (toString ([{}].map fun pc => (c.fetch (BitVec.ofNat 32 pc)).map (·.len)))\n",
            image.lean(),
            pcs.join(", ")
        ),
    )
    .unwrap();
    let out = lean_eval(&lake, &file);
    let answers: Vec<&str> = out
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    assert_eq!(
        answers,
        [
            format!("[{}, {}]", codes[0].base, codes[1].base),
            format!("[{}]", lens.join(", ")),
        ]
    );
}

// --- Inputs that must be refused -------------------------------------------

fn err(bytes: &[u8], sym: &str) -> String {
    function(bytes, sym).expect_err("must be refused")
}

#[test]
fn refuses_what_is_not_rv32_little_endian_elf() {
    let (img, _, _) = image();
    // Not an ELF file at all, and every truncation of a good one.
    assert!(err(b"hello world, this is not an elf file", "first").contains("not an ELF"));
    for n in 0..img.len() {
        assert!(function(&img[..n], "sum_flash").is_err(), "{n} bytes");
    }
    // ELFCLASS64.
    let secs = [Sec {
        name: ".text",
        kind: PROGBITS,
        flags: AX,
        addr: 0x1000,
        data: vec![1, 0],
    }];
    let syms = [Sym {
        name: "f",
        value: 0x1000,
        size: 2,
        kind: STT_FUNC,
        shndx: 1,
    }];
    let e64 = elfbuild::build(true, ET_EXEC, EM_RISCV, 0, &secs, &syms);
    assert!(Elf::parse(&e64).is_ok());
    assert!(err(&e64, "f").contains("ELFCLASS32"));
    // The same file as ELF32 is fine, so the class is what was refused.
    let e32 = elfbuild::build(false, ET_EXEC, EM_RISCV, 0, &secs, &syms);
    assert_eq!(
        function(&e32, "f").unwrap(),
        Code {
            base: 0x1000,
            halves: vec![1]
        }
    );
    // Big-endian.
    let mut be = e32.clone();
    be[5] = 2;
    assert!(err(&be, "f").contains("little-endian"));
    // Another machine (x86-64 is 62).
    let mut m = e32.clone();
    m[18..20].copy_from_slice(&62u16.to_le_bytes());
    assert!(err(&m, "f").contains("e_machine 62"));
    // A shared object.
    let dynamic = elfbuild::build(false, 3, EM_RISCV, 0, &secs, &syms);
    assert!(err(&dynamic, "f").contains("e_type 3"));
}

fn with_flags(bytes: &[u8], flags: u32) -> Vec<u8> {
    let mut b = bytes.to_vec();
    b[36..40].copy_from_slice(&flags.to_le_bytes()); // e_flags of an ELF32 header
    b
}

#[test]
fn e_flags_follow_the_psabi() {
    let (img, _, _) = image();
    assert!(function(&img, "first").is_ok());
    // Allowed: RVC set or not, TSO.
    for ok in [0x0, 0x1, 0x10, 0x11] {
        assert!(function(&with_flags(&img, ok), "first").is_ok(), "{ok:#x}");
    }
    for (flags, what) in [
        (0x3, "single-float"),
        (0x5, "double-float"),
        (0x7, "quad-float"),
        (0x2, "single-float"),
        (0x9, "RVE"),
        (0x20, "reserved"),
        (0x8001, "reserved"),
    ] {
        let e = err(&with_flags(&img, flags), "first");
        assert!(e.contains(what), "{flags:#x}: {e}");
    }
}

#[test]
fn hard_float_objects_from_clang_are_refused() {
    // ilp32f sets EF_RISCV_FLOAT_ABI_SINGLE, ilp32d the DOUBLE value. EF_RISCV_RVE is
    // covered by `e_flags_follow_the_psabi`, since not every clang takes rv32e.
    let f = compile("f", "rv32imfc", "ilp32f");
    assert_eq!(Elf::parse(&f).unwrap().flags & 0x6, 0x2);
    assert!(err(&f, "first").contains("single-float"));
    let d = compile("d", "rv32imafdc", "ilp32d");
    assert_eq!(Elf::parse(&d).unwrap().flags & 0x6, 0x4);
    assert!(err(&d, "first").contains("double-float"));
}

#[test]
fn refuses_symbols_that_are_not_one_whole_function() {
    let exec = |name: &'static str, value, size, kind, shndx| {
        let secs = [
            Sec {
                name: ".a",
                kind: PROGBITS,
                flags: AX,
                addr: 0x1000,
                data: vec![0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00],
            },
            Sec {
                name: ".d",
                kind: PROGBITS,
                flags: A,
                addr: 0x2000,
                data: vec![0; 8],
            },
            Sec {
                name: ".b",
                kind: PROGBITS,
                flags: AX,
                addr: 0x1000,
                data: vec![0x01, 0x00],
            },
        ];
        build_exec(
            &secs,
            &[Sym {
                name,
                value,
                size,
                kind,
                shndx,
            }],
            0,
        )
    };
    // Sanity: a good symbol.
    assert!(function(&exec("f", 0x1002, 4, STT_FUNC, 1), "f").is_ok());
    assert!(err(&exec("f", 0x1002, 4, STT_FUNC, 1), "g").contains("no symbol named g"));
    assert!(err(&exec("f", 0x1002, 4, 0, 1), "f").contains("not a function"));
    assert!(err(&exec("f", 0x1002, 0, STT_FUNC, 1), "f").contains("size 0"));
    assert!(
        err(&exec("f", 0x1002, 3, STT_FUNC, 1), "f").contains("whole number of 16-bit parcels")
    );
    assert!(
        err(&exec("f", 0x1003, 2, STT_FUNC, 1), "f").contains("whole number of 16-bit parcels")
    );
    // Undefined, absolute.
    assert!(err(&exec("f", 0x1000, 2, STT_FUNC, 0), "f").contains("not defined in a section"));
    assert!(err(&exec("f", 0x1000, 2, STT_FUNC, 0xfff1), "f").contains("not defined in a section"));
    // Runs past the end of the section; starts before it; lies in a data section.
    assert!(err(&exec("f", 0x1006, 4, STT_FUNC, 1), "f").contains("no allocated, executable"));
    assert!(err(&exec("f", 0x0ffe, 4, STT_FUNC, 1), "f").contains("no allocated, executable"));
    assert!(err(&exec("f", 0x2000, 4, STT_FUNC, 2), "f").contains("no allocated, executable"));
    // Two executable sections hold the range (.a and .b overlap at 0x1000..0x1002).
    assert!(
        err(&exec("f", 0x1000, 2, STT_FUNC, 1), "f").contains("more than one executable section")
    );
    // Does not fit in 32 bits.
    let secs = [Sec {
        name: ".a",
        kind: PROGBITS,
        flags: AX,
        addr: 0xffff_fffc,
        data: vec![1, 0, 1, 0, 1, 0, 1, 0],
    }];
    let wrap = build_exec(
        &secs,
        &[Sym {
            name: "f",
            value: 0xffff_fffc,
            size: 8,
            kind: STT_FUNC,
            shndx: 1,
        }],
        0,
    );
    assert!(err(&wrap, "f").contains("32-bit address space"));
}

#[test]
fn refuses_two_functions_of_one_name() {
    let secs = [Sec {
        name: ".a",
        kind: PROGBITS,
        flags: AX,
        addr: 0x1000,
        data: vec![1, 0, 1, 0],
    }];
    let syms = [
        Sym {
            name: "f",
            value: 0x1000,
            size: 2,
            kind: STT_FUNC,
            shndx: 1,
        },
        Sym {
            name: "f",
            value: 0x1002,
            size: 2,
            kind: STT_FUNC,
            shndx: 1,
        },
        Sym {
            name: "g",
            value: 0x1002,
            size: 2,
            kind: STT_FUNC,
            shndx: 1,
        },
    ];
    let img = build_exec(&secs, &syms, 0);
    let e = err(&img, "f");
    assert!(
        e.contains("2 function symbols are named f, at 0x1000, 0x1002"),
        "{e}"
    );
    assert!(function(&img, "g").is_ok());
}

#[test]
fn relocatable_symbols_must_lie_inside_their_section() {
    let secs = [Sec {
        name: ".flash.text",
        kind: PROGBITS,
        flags: AX,
        addr: 0,
        data: vec![1, 0, 1, 0],
    }];
    let obj = |value, size| {
        let syms = [Sym {
            name: "f",
            value,
            size,
            kind: STT_FUNC,
            shndx: 1,
        }];
        elfbuild::build(false, ET_REL, EM_RISCV, 0, &secs, &syms)
    };
    assert_eq!(
        function(&obj(2, 2), "f").unwrap(),
        Code {
            base: 2,
            halves: vec![1]
        }
    );
    assert!(err(&obj(2, 4), "f").contains("runs past the end"));
    // A data section is not code.
    let data = [Sec {
        name: ".data",
        kind: PROGBITS,
        flags: A,
        addr: 0,
        data: vec![1, 0],
    }];
    let syms = [Sym {
        name: "f",
        value: 0,
        size: 2,
        kind: STT_FUNC,
        shndx: 1,
    }];
    let o = elfbuild::build(false, ET_REL, EM_RISCV, 0, &data, &syms);
    assert!(err(&o, "f").contains("not an allocated, executable"));
}

/// The ESP32-C61 mask ROM (unit U17a): `esp32c61_rev100_rom.elf` of esp-rom-elfs 20260528.
fn rom_elf() -> Vec<u8> {
    let p = common::root().join("tests/rv32/fixtures/esp32c61_rev100_rom.elf");
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[test]
fn lean_runs_the_rom_save_restore_pairs() {
    use std::fmt::Write;
    let Some(lake) = common::lake_or_skip("lean_runs_the_rom_save_restore_pairs") else {
        return;
    };
    let rom = rom_elf();
    let mut source = include_str!("rv32gen/RomFrames.lean").to_owned();
    for (n, frame, peak, count) in [
        (0, 16, 16, 4),
        (4, 32, 64, 8),
        (8, 48, 64, 12),
        (12, 64, 64, 13),
    ] {
        let save = function(&rom, &format!("__riscv_save_{n}")).unwrap();
        let restore = function(&rom, &format!("__riscv_restore_{n}")).unwrap();
        writeln!(
            source,
            "\ndef save{n} := {}\ndef restore{n} := {}",
            save.lean(),
            restore.lean()
        )
        .unwrap();
        writeln!(
            source,
            "#guard RomFrames.roundTrip save{n} restore{n} {frame} {peak} {count}"
        )
        .unwrap();
    }
    source.push_str("#guard !RomFrames.roundTrip save4 restore0 32 64 8\n");
    let file = scratch("rom-frames").join("RomFrames.lean");
    std::fs::write(&file, source).unwrap();
    lean_eval(&lake, &file);
}

#[test]
fn a_jump_table_entry_is_one_jal_zero() {
    use nocompiler_rv::rv32_elf::stub;
    let rom = rom_elf();
    // `__call_Cache_Get_Line_Size`: `jal zero, Cache_Get_Line_Size`
    let s = stub(&rom, 0x4000_0614).unwrap();
    assert_eq!(s.name, "__call_Cache_Get_Line_Size");
    assert_eq!(s.code.base, 0x4000_0614);
    assert_eq!(s.code.halves.len(), 2);
    assert_eq!(s.target, 0x4002_ae14);
    // the two `c.unimp` parcels in the table are not an entry
    let e = stub(&rom, 0x4000_080c).unwrap_err();
    assert!(e.contains("not one 32-bit `jal zero"), "{e}");
    // an address of `.text` is not in the table
    let e = stub(&rom, 0x4002_ae14).unwrap_err();
    assert!(e.contains("not in the jump table"), "{e}");
    // the firmware has no jump table
    assert!(stub(&fixture_elf(), 0x4000_0614).is_err());
}
