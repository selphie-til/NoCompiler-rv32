//! The CLI and RISC-V 32 (ESP32-C61, RV32IMC): `nocompiler safe disasm` lists a function of an
//! ELF32 file, every command that checks or proves refuses riscv32 with the Phase 4 message and
//! a non-zero status, and `--target riscv` still means riscv64.
//!
//! The objects are built by clang (`--target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32`).
//! Missing clang or llvm-objdump fails the test; it does not skip. CLANG and LLVM_OBJDUMP name
//! them; otherwise `clang` and `llvm-objdump` on PATH, then Homebrew's LLVM.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

const REFUSAL: &str =
    "riscv32: the type checker and its Lean proof are not implemented yet (Phase 4)";

const C_SOURCE: &str = r#"
__attribute__((section(".flash.text"))) unsigned sum(const unsigned *p, unsigned n) {
    unsigned s = 0;
    for (unsigned i = 0; i < n; i++) s += p[i];
    return s;
}
__attribute__((section(".iram0.text"))) unsigned mix(unsigned a, unsigned b) {
    return (a ^ (b << 3)) % 11 + (a >> 2);
}
"#;

/// A typed assembly file written for riscv32: only the `#! target` line says so.
const RV32_TYPED: &str = "#! target riscv32\n\
    .text\n\
    .globl f\n\
    #: fn f() -> ()\n\
    f:\n\
    \tret\n";

fn tool(var: &str, names: &[&str]) -> String {
    let cands: Vec<String> = match std::env::var(var) {
        Ok(v) => vec![v],
        Err(_) => names.iter().map(|s| s.to_string()).collect(),
    };
    cands
        .iter()
        .find(|c| {
            Command::new(c)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .unwrap_or_else(|| {
            panic!("none of {cands:?} runs (set {var}); this test does not skip without it")
        })
        .clone()
}

fn clang() -> String {
    tool(
        "CLANG",
        &[
            "clang",
            "/opt/homebrew/opt/llvm/bin/clang",
            "clang-20",
            "clang-19",
        ],
    )
}

fn objdump() -> String {
    tool(
        "LLVM_OBJDUMP",
        &[
            "llvm-objdump",
            "/opt/homebrew/opt/llvm/bin/llvm-objdump",
            "llvm-objdump-20",
            "llvm-objdump-19",
        ],
    )
}

fn nc(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .output()
        .unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Scratch {
        let d =
            std::env::temp_dir().join(format!("nocompiler-cli-rv32-{}-{tag}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        Scratch(d)
    }
    fn path(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The RV32IMC object of `C_SOURCE`, built once.
fn object() -> &'static str {
    static OBJ: OnceLock<String> = OnceLock::new();
    OBJ.get_or_init(|| {
        let dir =
            std::env::temp_dir().join(format!("nocompiler-cli-rv32-obj-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("t.c");
        let obj = dir.join("t.o");
        std::fs::write(&src, C_SOURCE).unwrap();
        let out = Command::new(clang())
            .args([
                "--target=riscv32-unknown-elf",
                "-march=rv32imc",
                "-mabi=ilp32",
                "-O1",
                "-mno-relax",
                "-c",
            ])
            .arg(&src)
            .arg("-o")
            .arg(&obj)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "clang: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        obj.to_str().unwrap().to_owned()
    })
}

/// What `llvm-objdump -d` says about one function: address, length in bytes and the encoding
/// as the instruction value (`1141`, `00b05f63`). Older llvm-objdump prints the bytes one by
/// one in memory order (`41 11`); both are read. The bytes field ends at the first tab.
fn objdump_function(object: &str, sym: &str) -> Vec<(u32, usize, String)> {
    let out = Command::new(objdump())
        .arg("-d")
        .arg(format!("--disassemble-symbols={sym}"))
        .arg(object)
        .output()
        .unwrap();
    assert!(out.status.success());
    let mut insns = Vec::new();
    for l in String::from_utf8(out.stdout).unwrap().lines() {
        let Some(field) = l.split('\t').next() else {
            continue;
        };
        let Some((addr, bytes)) = field.trim_start().split_once(':') else {
            continue;
        };
        let Ok(addr) = u32::from_str_radix(addr, 16) else {
            continue;
        };
        let tokens: Vec<&str> = bytes.split_whitespace().collect();
        if tokens.is_empty() || !l.contains('\t') {
            continue;
        }
        let value = if tokens.len() == 1 {
            tokens[0].to_owned()
        } else {
            tokens.iter().rev().copied().collect()
        };
        insns.push((addr, value.len() / 2, value));
    }
    insns
}

/// The listed instructions of `safe disasm`: address, length, encoding, text.
fn parse_listing(text: &str) -> Vec<(u32, usize, String, String)> {
    text.lines()
        .filter(|l| l.starts_with("0x"))
        .map(|l| {
            let mut f = l.split_whitespace();
            let addr = u32::from_str_radix(f.next().unwrap().trim_start_matches("0x"), 16).unwrap();
            let len = f.next().unwrap().parse().unwrap();
            let enc = f.next().unwrap().to_owned();
            (addr, len, enc, f.collect::<Vec<_>>().join(" "))
        })
        .collect()
}

/// `safe disasm` of `sym` in `obj`, checked against llvm-objdump (addresses, lengths and
/// encodings); returns the listing, the objdump rows and the raw text.
fn disasm_agrees_with_objdump(obj: &str, sym: &str) -> (Vec<(u32, usize, String, String)>, String) {
    let out = nc(&[
        "safe",
        "disasm",
        obj,
        "--function",
        sym,
        "--target",
        "riscv32",
    ]);
    assert_eq!(out.status.code(), Some(0), "{sym}: {}", stderr(&out));
    let text = stdout(&out);
    let listing = parse_listing(&text);
    let want = objdump_function(obj, sym);
    assert!(!want.is_empty(), "objdump found nothing for {sym}");
    assert_eq!(
        listing
            .iter()
            .map(|(a, n, e, _)| (*a, *n, e.clone()))
            .collect::<Vec<_>>(),
        want,
        "{sym}"
    );
    // the header names the function, its address and its size
    let last = want.last().unwrap();
    let size = last.0 + last.1 as u32 - want[0].0;
    assert!(text.starts_with(&format!("{sym}: {:#010x}, {size} bytes\n", want[0].0)));
    assert!(!text.contains("NoCompiler.RV32.Code"));
    // every function ends in `ret` (jalr zero, 0(ra))
    assert_eq!(listing.last().unwrap().3, "jalr zero, 0(ra)", "{sym}");
    (listing, text)
}

/// Which instruction lengths a compiler picks is its business (clang 18 emits only 16-bit
/// instructions for `sum`, clang 23 a 32-bit `bne`), so the mix is asserted over the object's
/// functions: `ret` is `c.jr ra` for every compiler, and `mix` cannot be done without a 32-bit
/// `mul`/`mulhu`/`rem` (RV32IMC has no compressed form of them) for `% 11`.
#[test]
fn disasm_lists_a_flash_text_function() {
    let obj = object();
    let (sum, text) = disasm_agrees_with_objdump(obj, "sum");
    assert!(sum.len() > 4, "{text}");
    // a loop: some conditional branch targets an absolute address inside the function (a
    // compressed `c.bnez` is listed as `bne rs, zero, target`)
    let end = sum.last().unwrap().0;
    assert!(sum.iter().any(|i| {
        let m = i.3.split_whitespace().next().unwrap_or("");
        ["beq", "bne", "blt", "bge", "bltu", "bgeu"].contains(&m)
            && i.3
                .rsplit(", ")
                .next()
                .and_then(|t| u32::from_str_radix(t.trim_start_matches("0x"), 16).ok())
                .is_some_and(|t| t <= end)
    }));
    let (mix, _) = disasm_agrees_with_objdump(obj, "mix");
    let both = |l: &[(u32, usize, String, String)], n| l.iter().any(|i| i.1 == n);
    assert!(
        both(&sum, 2) || both(&mix, 2),
        "no 16-bit instruction in {sum:?} {mix:?}"
    );
    assert!(
        both(&sum, 4) || both(&mix, 4),
        "no 32-bit instruction in {sum:?} {mix:?}"
    );
}

#[test]
fn disasm_lean_prints_the_code_term_and_reads_the_other_section() {
    let obj = object();
    let out = nc(&["safe", "disasm", obj, "--function", "mix", "--lean"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let text = stdout(&out);
    assert!(text.contains(": NoCompiler.RV32.Code)"), "{text}");
    assert!(text.contains("halves := #[") && text.contains("#16"));
    let want = objdump_function(obj, "mix");
    let listing = parse_listing(&text);
    assert_eq!(listing.len(), want.len());
    // every encoding appears as a parcel (the 32-bit ones as two, low half first)
    for (_, _, enc) in &want {
        let parcels: Vec<String> = match enc.len() {
            4 => vec![enc.clone()],
            _ => vec![enc[4..].to_owned(), enc[..4].to_owned()],
        };
        for p in parcels {
            assert!(
                text.contains(&format!("0x{p}#16")),
                "{p} missing from {text}"
            );
        }
    }
}

#[test]
fn disasm_rejects_what_is_not_an_rv32_function() {
    let obj = object();
    let missing = nc(&["safe", "disasm", obj, "--function", "nope"]);
    assert_eq!(missing.status.code(), Some(3));
    assert!(
        stderr(&missing).contains("no symbol named nope"),
        "{}",
        stderr(&missing)
    );
    // an RV64 object is not RV32 code
    let dir = Scratch::new("rv64");
    let (src, o64) = (dir.path("t.c"), dir.path("t64.o"));
    std::fs::write(&src, "unsigned long f(unsigned long a) { return a + 1; }\n").unwrap();
    let built = Command::new(clang())
        .args([
            "--target=riscv64-unknown-elf",
            "-march=rv64im",
            "-mabi=lp64",
            "-O1",
            "-c",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&o64)
        .output()
        .unwrap();
    assert!(built.status.success());
    let wrong = nc(&["safe", "disasm", &o64, "--function", "f"]);
    assert_eq!(wrong.status.code(), Some(3));
    assert!(stderr(&wrong).contains("ELFCLASS32"), "{}", stderr(&wrong));
}

/// Every command that checks or proves refuses riscv32 before it reads further: the Phase 4
/// message, status 3, and never a verdict.
#[test]
fn checking_commands_refuse_riscv32() {
    let obj = object();
    let dir = Scratch::new("refuse");
    let rv32 = dir.path("f.s");
    std::fs::write(&rv32, RV32_TYPED).unwrap();
    let spec = format!("{rv32}:f");
    let range = format!("{obj}:0:4");
    let cases: Vec<(&str, Vec<&str>)> = vec![
        (
            "--target",
            vec!["safe", "check", "--target", "riscv32", &rv32],
        ),
        (
            "--target rv32",
            vec!["safe", "check", "--target", "rv32", &rv32],
        ),
        ("#! target line", vec!["safe", "check", &rv32]),
        ("--image", vec!["safe", "check", &rv32, "--image", obj]),
        ("the ELF as FILE", vec!["safe", "check", obj]),
        ("link", vec!["safe", "link", &rv32]),
        ("prove", vec!["safe", "prove", &rv32]),
        (
            "skeleton",
            vec!["safe", "skeleton", obj, "--function", "sum"],
        ),
        (
            "skeleton --target",
            vec![
                "safe",
                "skeleton",
                obj,
                "--function",
                "sum",
                "--target",
                "riscv32",
            ],
        ),
        ("verify-text", vec!["safe", "verify-text", &rv32, obj]),
        (
            "equiv prove --target",
            vec!["equiv", "prove", &spec, &spec, "--target", "riscv32"],
        ),
        ("equiv prove #!", vec!["equiv", "prove", &spec, &spec]),
        (
            "equiv check",
            vec!["equiv", "check", "--left", &range, "--right", &range],
        ),
        (
            "equiv infer",
            vec!["equiv", "infer", "--left", &range, "--right", &range],
        ),
        ("equiv sig", vec!["equiv", "sig", &rv32]),
        ("verify", vec!["verify", &spec, &spec]),
    ];
    for (name, args) in cases {
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(3), "{name}: {args:?}\n{all}");
        assert!(all.contains(REFUSAL), "{name}: {args:?}\n{all}");
        assert!(!all.contains(": checked"), "{name}: {all}");
    }
}

#[test]
fn riscv_still_means_riscv64() {
    let sum = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/typed/sum.s");
    let sum = sum.to_str().unwrap();
    for extra in [
        &[][..],
        &["--target", "riscv"],
        &["--target", "riscv64"],
        &["--target", "rv64"],
    ] {
        let mut args = vec!["safe", "check", sum];
        args.extend_from_slice(extra);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{extra:?}: {text}{}",
            stderr(&out)
        );
        let checked: Vec<&str> = text.lines().filter(|l| l.contains(": checked")).collect();
        assert_eq!(checked.len(), 3, "{extra:?}: {text}");
        assert!(!text.contains("REJECTED") && !stderr(&out).contains("riscv32"));
    }
}

/// The committed ESP-IDF firmware (`tests/rv32/fixtures/esp32c61.elf`): an `ET_EXEC` image with
/// no `.text`, code in `.flash.text` and `.iram0.text`. The listing is what GNU objdump
/// recorded in `esp32c61.txt` for the same function (addresses, lengths and encodings).
#[test]
fn disasm_reads_the_esp32c61_firmware_fixture() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let elf = root.join("tests/rv32/fixtures/esp32c61.elf");
    let record = std::fs::read_to_string(root.join("tests/rv32/fixtures/esp32c61.txt")).unwrap();
    for (name, count) in [("nc_qmul", 6), ("nc_sum", 11), ("nc_pixel_index", 10)] {
        let out = nc(&["safe", "disasm", elf.to_str().unwrap(), "--function", name]);
        assert_eq!(out.status.code(), Some(0), "{name}: {}", stderr(&out));
        let listing = parse_listing(&stdout(&out));
        assert_eq!(listing.len(), count, "{name}: {}", stdout(&out));
        // objdump's line for each instruction: "42006254:\t4781  \tc.li\ta5,0".
        for (addr, len, enc, _) in &listing {
            let line = format!("{addr:08x}:\t{enc}");
            assert!(
                record.contains(&line),
                "{name}: objdump recorded nothing like {line:?} (length {len})"
            );
        }
    }
}
