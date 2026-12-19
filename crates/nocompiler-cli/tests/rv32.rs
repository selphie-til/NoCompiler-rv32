//! The CLI and RISC-V 32 (ESP32-C61, RV32IMC): `nocompiler safe disasm` lists a function of an
//! ELF32 file, `nocompiler safe check ELF --target riscv32 --function SYM --ann FILE` checks one
//! (and refuses everything else riscv32 that `safe check` takes), `nocompiler safe prove ELF
//! --function SYM --ann FILE` proves one in Lean (`proved`, which `checked` is not), every other
//! command that checks or proves refuses riscv32 with the Phase 4 message and a non-zero status,
//! and `--target riscv` still means riscv64.
//!
//! The objects are built by clang (`--target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32`).
//! Missing clang or llvm-objdump fails the test; it does not skip. CLANG and LLVM_OBJDUMP name
//! them; otherwise `clang` and `llvm-objdump` on PATH, then Homebrew's LLVM.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

#[path = "../../nocompiler-rv/tests/common/mod.rs"]
mod common;

const REFUSAL: &str =
    "riscv32: the type checker and its Lean proof are not implemented yet (Phase 4)";

/// What `safe check` says of a riscv32 typed assembly text, and of an ELF32 given without
/// `--function` and `--ann`.
const TEXT_REFUSAL: &str = "riscv32: typed assembly text is not checked; check one function of an ELF32 image: nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann";
const NEEDS_FUNCTION: &str =
    "riscv32: safe check takes functions of an ELF32 image: give --function SYM and --ann FILE.ann";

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
        if tokens.is_empty()
            || !l.contains('\t')
            || !tokens
                .iter()
                .all(|t| t.len() % 2 == 0 && t.bytes().all(|b| b.is_ascii_hexdigit()))
        {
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

/// `safe check` has no riscv32 front end for typed assembly text: it says so, with status 3 and
/// never a verdict. An ELF32 image is checked one function at a time (`--function`, `--ann`).
#[test]
fn safe_check_refuses_what_it_cannot_check_for_riscv32() {
    let obj = object();
    let dir = Scratch::new("refuse-check");
    let rv32 = dir.path("f.s");
    std::fs::write(&rv32, RV32_TYPED).unwrap();
    let cases: Vec<(&str, Vec<&str>, &str)> = vec![
        (
            "--target",
            vec!["safe", "check", "--target", "riscv32", &rv32],
            TEXT_REFUSAL,
        ),
        (
            "--target rv32",
            vec!["safe", "check", "--target", "rv32", &rv32],
            TEXT_REFUSAL,
        ),
        ("#! target line", vec!["safe", "check", &rv32], TEXT_REFUSAL),
        (
            "--image",
            vec!["safe", "check", &rv32, "--image", obj],
            TEXT_REFUSAL,
        ),
        (
            "the ELF as FILE",
            vec!["safe", "check", obj],
            NEEDS_FUNCTION,
        ),
        (
            "the ELF and --function only",
            vec!["safe", "check", obj, "--function", "sum"],
            NEEDS_FUNCTION,
        ),
        (
            "the ELF and --ann only",
            vec!["safe", "check", obj, "--ann", &rv32],
            NEEDS_FUNCTION,
        ),
    ];
    for (name, args, message) in cases {
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(3), "{name}: {args:?}\n{all}");
        assert!(all.contains(message), "{name}: {args:?}\n{all}");
        assert!(!all.contains(": checked"), "{name}: {all}");
    }
    // `--function` and `--ann` are for riscv32 images only
    let sum = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/typed/sum.s");
    let sum = sum.to_str().unwrap();
    let out = nc(&["safe", "check", sum, "--function", "sum"]);
    assert_eq!(out.status.code(), Some(2), "{}", stderr(&out));
    assert!(
        stderr(&out).contains("riscv32 ELF32 image"),
        "{}",
        stderr(&out)
    );
}

/// Every other command that checks or proves refuses riscv32 before it reads further: the
/// Phase 4 message, status 3, and never a verdict. (`safe prove` of a riscv32 typed assembly text is
/// one of them; of an ELF32 function it proves, `safe_prove_proves_firmware_functions`.)
#[test]
fn other_checking_commands_refuse_riscv32() {
    let obj = object();
    let dir = Scratch::new("refuse");
    let rv32 = dir.path("f.s");
    std::fs::write(&rv32, RV32_TYPED).unwrap();
    let spec = format!("{rv32}:f");
    let range = format!("{obj}:0:4");
    let cases: Vec<(&str, Vec<&str>)> = vec![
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

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixture_elf() -> String {
    root()
        .join("tests/rv32/fixtures/esp32c61.elf")
        .to_str()
        .unwrap()
        .to_owned()
}

fn fixture_ann(name: &str) -> String {
    root()
        .join(format!("tests/rv32/fixtures/{name}.ann"))
        .to_str()
        .unwrap()
        .to_owned()
}

/// `safe check ELF --target riscv32 --function SYM --ann FILE.ann` on the three functions of
/// the ESP32-C61 firmware fixture: `checked`, status 0; and the Lean record it exports.
#[test]
fn safe_check_checks_firmware_functions() {
    let elf = fixture_elf();
    let dir = Scratch::new("check-fw");
    for name in [
        "nc_sum",
        "nc_qmul",
        "nc_pixel_index",
        "vListInitialiseItem",
        "vListInitialise",
    ] {
        let ann = fixture_ann(name);
        let lean = dir.path(&format!("{name}.lean"));
        let out = nc(&[
            "safe",
            "check",
            &elf,
            "--target",
            "riscv32",
            "--function",
            name,
            "--ann",
            &ann,
            "--export-lean",
            &lean,
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{name}: {text}{}", stderr(&out));
        assert!(
            text.starts_with(&format!("{name}: checked (")),
            "{name}: {text}"
        );
        let module = std::fs::read_to_string(&lean).unwrap();
        assert!(
            module.starts_with("import NoCompiler.RV32.Sound.Main"),
            "{name}"
        );
        assert!(
            module.contains("theorem chk : fn.check code = true"),
            "{name}"
        );
        assert!(module.contains("fn.check_sound code T chk"), "{name}");
        // the target is read from the image, so `--target` may be left out
        let out = nc(&["safe", "check", &elf, "--function", name, "--ann", &ann]);
        assert_eq!(out.status.code(), Some(0), "{name}: {}", stdout(&out));
    }
}

/// A rejection names the function, the instruction (offset and address), the rule and why; the
/// exit status is 1, and `--export-lean` still writes the record, as a `check = false` module.
#[test]
fn safe_check_rejects_with_the_rule_and_the_offset() {
    let elf = fixture_elf();
    let dir = Scratch::new("reject-fw");
    let text = std::fs::read_to_string(fixture_ann("nc_sum")).unwrap();
    std::fs::write(
        dir.path("short.ann"),
        text.replace("bytes[4n]", "bytes[4n - 4]"),
    )
    .unwrap();
    let lean = dir.path("short.lean");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "nc_sum",
        "--ann",
        &dir.path("short.ann"),
        "--export-lean",
        &lean,
    ]);
    let all = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{all}{}", stderr(&out));
    assert!(
        all.contains(
            "nc_sum: REJECTED nc_sum+0x12 (0x42006266): [load] the 4-byte access at p + 4i"
        ),
        "{all}"
    );
    assert!(!all.contains(": checked"), "{all}");
    let module = std::fs::read_to_string(&lean).unwrap();
    assert!(module.contains("theorem chk : fn.check code = false"));
    assert!(module.contains("example : fn.instr code 9 = false"));
}

/// A store to a block of the peripheral window that no store may write (U14c; HP_APM since unit
/// U21a opened the CACHE word this test used) is a `[store]` rejection that names the block, and
/// `safe prove` does not run Lean.
#[test]
fn safe_check_and_prove_refuse_a_store_to_a_denied_block() {
    let elf = fixture_elf();
    let dir = Scratch::new("reject-deny");
    let ann = dir.path("apm.ann");
    std::fs::write(
        &ann,
        "#: fn apm_hal_enable_ctrl_filter_all [e]\n#:   in     a0: int(e)\n#:   stack  0\n",
    )
    .unwrap();
    for cmd in ["check", "prove"] {
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "apm_hal_enable_ctrl_filter_all",
            "--ann",
            &ann,
        ]);
        let all = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{all}{}", stderr(&out));
        assert!(
            all.contains("apm_hal_enable_ctrl_filter_all: REJECTED apm_hal_enable_ctrl_filter_all+0x8 (0x42008d70): [store] "),
            "{all}"
        );
        assert!(
            all.contains("is not known to be apart from HP_APM [0x60099000, 0x6009a000), a block no store may write"),
            "{all}"
        );
    }
}

/// Bad inputs are status 3 and say which: the file and line of an annotation, the missing
/// function, an unreadable `.ann`; and the flags that mean nothing for a riscv32 function (a
/// proof request among them) are refused, not ignored.
#[test]
fn safe_check_riscv32_bad_inputs() {
    let elf = fixture_elf();
    let dir = Scratch::new("bad-fw");
    let good = fixture_ann("nc_sum");
    // a syntax error on line 17 of the annotation
    let text = std::fs::read_to_string(&good).unwrap();
    let bad = dir.path("bad.ann");
    std::fs::write(&bad, text.replace("inv [i]", "inv [i")).unwrap();
    let out = nc(&["safe", "check", &elf, "--function", "nc_sum", "--ann", &bad]);
    assert_eq!(out.status.code(), Some(3), "{}", stdout(&out));
    assert!(
        stderr(&out).contains("bad.ann:17: [annotation] "),
        "{}",
        stderr(&out)
    );
    // an annotation that is fine but leaves a join unannotated: rejected (1), not invalid
    let text = std::fs::read_to_string(fixture_ann("nc_pixel_index")).unwrap();
    let nojoin = dir.path("nojoin.ann");
    std::fs::write(
        &nojoin,
        text.replace(
            "[at .Lnc_pixel_index_16]
#: join
",
            "",
        ),
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "nc_pixel_index",
        "--ann",
        &nojoin,
    ]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(
        stdout(&out).contains("nc_pixel_index: REJECTED nc_pixel_index+0x16 (0x4080189e): [annotation] 2 edges arrive here"),
        "{}",
        stdout(&out)
    );
    // no such function, no such annotation file
    let out = nc(&["safe", "check", &elf, "--function", "nope", "--ann", &good]);
    assert_eq!(out.status.code(), Some(3));
    assert!(
        stderr(&out).contains("no symbol named nope"),
        "{}",
        stderr(&out)
    );
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "nc_sum",
        "--ann",
        "/nonexistent.ann",
    ]);
    assert_eq!(out.status.code(), Some(3));
    // flags that do not apply
    for flag in [
        vec!["--prove"],
        vec!["--certs"],
        vec!["--states"],
        vec!["--ledger", "out.json"],
        vec!["--image", "x.elf"],
    ] {
        let mut args = vec![
            "safe",
            "check",
            &elf,
            "--function",
            "nc_sum",
            "--ann",
            &good,
        ];
        args.extend(flag.iter());
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        // `--prove` is a clap error until `--image` and `--export-lean` come with it
        assert!(
            matches!(out.status.code(), Some(2) | Some(3)),
            "{flag:?}: {all}"
        );
        assert!(!all.contains(": checked"), "{flag:?}: {all}");
    }
    // `--prove` with what clap wants for it: refused with the riscv32 message
    let lean = dir.path("p.lean");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "nc_sum",
        "--ann",
        &good,
        "--prove",
        "--image",
        &elf,
        "--export-lean",
        &lean,
    ]);
    assert_eq!(out.status.code(), Some(3), "{}", stderr(&out));
    assert!(
        stderr(&out).contains("--prove is not available for riscv32"),
        "{}",
        stderr(&out)
    );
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

/// `safe prove` on the three functions of the firmware fixture: the Lean kernel proves
/// `Meets` for the bytes of the ELF (`proved`, the theorem and its axioms named, status 0), a
/// JSON row and a ledger are written on request, and the module is kept with `--log-dir`.
/// Needs Lean (`lake` and a built `lean/`): skipped without, a failure with
/// NOCOMPILER_REQUIRE_RV32_ORACLES=1 (CI's `core` job).
#[test]
fn safe_prove_proves_firmware_functions() {
    const TEST: &str = "safe_prove_proves_firmware_functions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-fw");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Main\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let rows = dir.path("rows.jsonl");
    for name in [
        "nc_sum",
        "nc_qmul",
        "nc_pixel_index",
        "vListInitialiseItem",
        "vListInitialise",
    ] {
        let ann = fixture_ann(name);
        let ledger = dir.path(&format!("{name}.ledger.json"));
        let logs = dir.path(&format!("{name}-logs"));
        std::fs::create_dir_all(&logs).unwrap();
        let out = nc(&[
            "safe",
            "prove",
            &elf,
            "--target",
            "riscv32",
            "--function",
            name,
            "--ann",
            &ann,
            "--out",
            &rows,
            "--ledger",
            &ledger,
            "--log-dir",
            &logs,
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{name}: {text}{}", stderr(&out));
        let theorem = format!("RV32Prove.fn_{name}.proved");
        assert!(
            text.starts_with(&format!(
                "{name}: proved (theorem {theorem}; axioms propext, Classical.choice, Quot.sound; "
            )),
            "{name}: {text}"
        );
        assert!(
            !text.contains("checked") && !text.contains("NOT PROVED"),
            "{text}"
        );
        // the module the kernel checked: the function's bytes and the statement of `Meets`
        let module =
            std::fs::read_to_string(Path::new(&logs).join(format!("rv32_fn_{name}.lean"))).unwrap();
        assert!(module.contains("def code : NoCompiler.RV32.Code"), "{name}");
        assert!(
            module
                .contains("NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig"),
            "{name}"
        );
        // and that `Meets` is not vacuous: some entry state satisfies the precondition, and the
        // permission of that run is clear of the code (`Protected`)
        assert!(
            module.contains("theorem pre_sat (T : NoCompiler.RV32.TokEnv)"),
            "{name}"
        );
        assert!(
            module.contains("(NoCompiler.RV32.Sig.spec fn.sig T).pre a s"),
            "{name}"
        );
        assert!(
            module.contains(
                "NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s)"
            ),
            "{name}"
        );
        assert!(!module.contains("sorry") && !module.contains("native_decide"));
        // the ledger marks it proved, with the theorem and the axioms
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let f = &led["files"][0]["functions"][0];
        assert_eq!(f["name"], name);
        assert_eq!(f["status"], "proved");
        assert_eq!(f["kernel"]["result"], "proved");
        assert_eq!(f["evidence"]["axioms"].as_array().unwrap().len(), 3);
        assert!(
            f["evidence"]["theorem"]
                .as_str()
                .unwrap()
                .starts_with(&theorem),
            "{f}"
        );
    }
    let rows = std::fs::read_to_string(&rows).unwrap();
    let rows: Vec<serde_json::Value> = rows
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(rows.len(), 5);
    assert!(
        rows.iter()
            .all(|r| r["result"] == "proved" && r["target"] == "riscv32")
    );
    // the target is read from the image: `--target` may be left out
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "nc_qmul",
        "--ann",
        &fixture_ann("nc_qmul"),
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(
        stdout(&out).starts_with("nc_qmul: proved ("),
        "{}",
        stdout(&out)
    );
}

/// A closed set (U9b): `realtime_getres` and `monotonic_getres` (flash) call
/// `esp_system_get_time_resolution` (IRAM). Given together they are proved in one Lean run: a
/// `proved` line each, no assumed callee in the ledger.
#[test]
fn safe_prove_proves_a_closed_set_of_firmware_functions() {
    const TEST: &str = "safe_prove_proves_a_closed_set_of_firmware_functions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-set");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let names = [
        "realtime_getres",
        "monotonic_getres",
        "esp_system_get_time_resolution",
    ];
    let anns: Vec<String> = names.iter().map(|n| fixture_ann(n)).collect();
    let mut args = vec!["safe", "prove", &elf as &str];
    for (n, a) in names.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let ledger = dir.path("set.ledger.json");
    let rows = dir.path("rows.jsonl");
    let logs = dir.path("logs");
    std::fs::create_dir_all(&logs).unwrap();
    args.extend(["--ledger", &ledger, "--out", &rows, "--log-dir", &logs]);
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 3, "{text}");
    for (n, line) in names.iter().zip(&lines) {
        assert!(
            line.starts_with(&format!("{n}: proved (closed set of 3: ")),
            "{line}"
        );
        assert!(
            line.contains(
                "theorem RV32Prove.set_realtime_getres.proved; axioms propext, Classical.choice, Quot.sound; "
            ),
            "{line}"
        );
    }
    assert!(
        lines[0].contains("calls esp_system_get_time_resolution"),
        "{text}"
    );
    assert!(!lines[2].contains("calls "), "{text}");
    assert!(
        !text.contains("checked") && !text.contains("NOT PROVED"),
        "{text}"
    );
    // the module the kernel checked: the three segments, their disjointness, the table, `Prog.ok`
    let module =
        std::fs::read_to_string(Path::new(&logs).join("rv32_set_realtime_getres.lean")).unwrap();
    assert_eq!(module.matches("{ base := 0x").count(), 3, "three segments");
    assert!(module.contains("theorem disjoint : code.Disjoint = true := by decide +kernel"));
    assert!(
        module.contains(
            "theorem chk : NoCompiler.RV32.Prog.ok code prog = true := by decide +kernel"
        )
    );
    assert!(
        module.contains("callees := [(0x408002c4#32, sig_"),
        "the table"
    );
    assert!(!module.contains("sorry") && !module.contains("native_decide"));
    // the ledger: proved, with the callee proved in the same run and none assumed
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    let fs = led["files"][0]["functions"].as_array().unwrap();
    assert_eq!(fs.len(), 3);
    for (f, n) in fs.iter().zip(&names) {
        assert_eq!(f["name"], *n);
        assert_eq!(f["status"], "proved");
        assert_eq!(
            f["evidence"]["callees_assumed"],
            serde_json::json!([]),
            "{f}"
        );
        assert_eq!(f["evidence"]["axioms"].as_array().unwrap().len(), 3);
    }
    assert_eq!(
        fs[0]["evidence"]["callees_proved"],
        serde_json::json!(["esp_system_get_time_resolution"])
    );
    assert_eq!(fs[2]["evidence"]["callees_proved"], serde_json::json!([]));
    let rows = std::fs::read_to_string(&rows).unwrap();
    assert_eq!(rows.lines().count(), 3);
}

/// U18b: word fields of borrowed ranges. Three HAL functions whose first `lw` reads the peripheral
/// block's base from their context, given as one set (one Lean run): `proved`, status 0. The module
/// has the field in the signature and the witness writes its word. Needs Lean (see the tests above).
#[test]
fn safe_prove_proves_functions_with_word_fields() {
    const TEST: &str = "safe_prove_proves_functions_with_word_fields";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-fields");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let set = [
        (
            "pmu_hal_hp_set_sleep_active_backup_enable",
            "peripheral reads PMU; peripheral writes PMU; ",
        ),
        ("spi_flash_hal_check_status", "peripheral reads MSPI1; "),
        (
            "spi_flash_hal_gpspi_check_status",
            "peripheral reads SPI2; ",
        ),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    let logs = dir.path("logs");
    std::fs::create_dir_all(&logs).unwrap();
    let mut args = vec!["safe", "prove", &elf as &str, "--log-dir", &logs];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), set.len(), "{text}");
    for ((n, note), line) in set.iter().zip(&lines) {
        assert!(line.starts_with(&format!("{n}: proved (")), "{line}");
        assert!(line.contains(&format!("{note}theorem ")), "{line}");
        assert!(
            line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    let module = std::fs::read_to_string(
        Path::new(&logs).join("rv32_set_pmu_hal_hp_set_sleep_active_backup_enable.lean"),
    )
    .unwrap();
    // the field of the PMU's context (0x600B0000) on entry and on exit, and the words the witnesses
    // write
    assert_eq!(
        module
            .matches("{ off := 0, ty := (e (1611333632) []), byte := false }")
            .count(),
        2,
        "{module}"
    );
    assert!(
        module.contains("{ off := 4, ty := (e (1610625024) []), byte := false }"),
        "MSPI1"
    );
    assert_eq!(
        module.matches("#32, 0x600b0000#32)]").count(),
        1,
        "{module}"
    );
    assert_eq!(
        module.matches("#32, 0x60003000#32)]").count(),
        1,
        "{module}"
    );
    assert_eq!(
        module.matches("#32, 0x60081000#32)]").count(),
        1,
        "{module}"
    );
}

/// U18b: what the word fields do not allow, refused by the Rust checker or for want of a witness
/// before Lean runs: a field that leads into a block no store may write (`[store]`), no field (the
/// loaded word is unknown, `[load]`), a store into a field's bytes, a field that may be a global's
/// bytes (`[sig]`), and a field that is not 4-aligned (no witness, `[sig]`). Status 1 for each, and
/// Lean is not needed. (A function with fields that makes a call was `[call]` here until unit U22b,
/// which allows it; `safe_prove_proves_a_call_that_lends_fields` has the call rules of U22b.)
#[test]
fn safe_prove_refuses_word_fields_it_cannot_prove() {
    let elf = fixture_elf();
    let dir = Scratch::new("refuse-fields");
    let read = |n: &str| std::fs::read_to_string(fixture_ann(n)).unwrap();
    let edit = |n: &str, from: &str, to: &str| {
        let t = read(n);
        assert!(t.contains(from), "{n}: {from}");
        t.replacen(from, to, 1)
    };
    let pmu = "pmu_hal_hp_set_sleep_active_backup_enable";
    let field = "ro {0: int(0x600B0000)}";
    let cases: [(&str, String, Vec<&str>, &str); 5] = [
        (
            pmu,
            edit(pmu, field, "ro {0: int(0x600B1C00)}"),
            vec![],
            "[store] there is no borrowed read-write byte range; and it is not a word of the peripheral window a store may write: the 4-byte store at 1611340932 is not known to be apart from LP_WDT",
        ),
        (
            pmu,
            edit(pmu, field, "ro"),
            vec![],
            "+0xa (0x40802dca): [load] ",
        ),
        (
            "vListInitialiseItem",
            edit(
                "vListInitialiseItem",
                "bytes[20] rw",
                "bytes[20] rw {16: int(0)}",
            ),
            vec![],
            "[store] the 4-byte store at p + 16 is not known to miss the word field at p + 16",
        ),
        (
            pmu,
            edit(
                pmu,
                "#:   stack  0",
                "#:   global xTickCount ro\n#:   stack  0",
            ),
            vec![],
            "REJECTED [sig] the word field at p + 0 is not known to miss the global variable",
        ),
        (
            "spi_flash_hal_check_status",
            edit(
                "spi_flash_hal_check_status",
                "ro {4: int(0x60003000)}",
                "ro {2: int(0x60003000)}",
            ),
            vec![],
            "REJECTED [sig] the precondition has no satisfying assignment found (the entry constraint and the borrowed ranges contradict each other)",
        ),
    ];
    for (i, (name, text, callees, want)) in cases.iter().enumerate() {
        let ann = dir.path(&format!("{i}.ann"));
        std::fs::write(&ann, text).unwrap();
        let callee_anns: Vec<String> = callees.iter().map(|c| fixture_ann(c)).collect();
        let mut args = vec![
            "safe",
            "prove",
            &elf as &str,
            "--function",
            name,
            "--ann",
            &ann,
        ];
        for (c, a) in callees.iter().zip(&callee_anns) {
            args.extend(["--function", c, "--ann", a]);
        }
        let out = nc(&args);
        let all = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{i}: {all}{}", stderr(&out));
        assert!(all.contains(&format!("{name}: REJECTED")), "{i}: {all}");
        assert!(all.contains(want), "{i}: {all}");
        assert!(!all.contains(": proved ("), "{i}: {all}");
    }
}

/// U18c: the modem clock registers that `ioDeny` leaves open (docs/rv32/u18-loaded-ptr-design.md).
/// Three of the `modem_clock` functions in one run (one Lean process): a two-level field to
/// MODEM_LPCON + 0x18, a one-level field to MODEM_SYSCON + 0x14, and one to MODEM_LPCON + 0xc. Each
/// line `proved` with its register in the report, and the witness writes the HAL context's two words.
/// Needs Lean (see the tests above).
#[test]
fn safe_prove_proves_the_modem_clock_functions() {
    const TEST: &str = "safe_prove_proves_the_modem_clock_functions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-modem");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let set = [
        ("modem_clock_coex_configure", "MODEM_LPCON_CLK_CONF"),
        (
            "modem_clock_hal_enable_modem_common_fe_clock",
            "MODEM_SYSCON_CLK_CONF1",
        ),
        (
            "modem_clock_hal_deselect_all_wifi_lpclk_source",
            "MODEM_LPCON_WIFI_LP_CLK_CONF",
        ),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    let logs = dir.path("logs");
    std::fs::create_dir_all(&logs).unwrap();
    let mut args = vec!["safe", "prove", &elf as &str, "--log-dir", &logs];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), set.len(), "{text}");
    for ((n, block), line) in set.iter().zip(&lines) {
        assert!(line.starts_with(&format!("{n}: proved (")), "{line}");
        assert!(
            line.contains(&format!(
                "peripheral reads {block}; peripheral writes {block}; theorem "
            )),
            "{line}"
        );
        assert!(
            line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    let module =
        std::fs::read_to_string(Path::new(&logs).join("rv32_set_modem_clock_coex_configure.lean"))
            .unwrap();
    // every witness writes MODEM_SYSCON's and MODEM_LPCON's bases into its HAL context
    for word in ["#32, 0x600a9c00#32)", "#32, 0x600af000#32)"] {
        assert_eq!(module.matches(word).count(), 3, "{word}: {module}");
    }
}

/// U21b: the words unit U21a cut out of CACHE and MSPI0 (docs/rv32/u21-periph-rest-design.md).
/// One run (one Lean process) of `esp_cache_err_clear_active_err` (CACHE + 0x16c), its tail caller
/// `panic_clear_active_interrupts`, and the XTS_AES functions `spi_flash_encryption_hal_enable`
/// (MSPI0 + 0x344, and HP_SYSTEM), `_destroy` (+ 0x354) and `_enable_pseudo_rounds` (+ 0x38c). Each
/// line is `proved` with the range it writes in the report. Then, without Lean,
/// `spi_flash_encryption_hal_done` is still refused: its two loops wait on XTS_STATE (`[rank]`), and
/// its store to XTS_RELEASE, which U21a left denied, is `[store]`.
///
/// U21c: INTPRI + 0x90 (CPU_INTR_FROM_CPU_0, under IO-4). A second Lean run: the closed set of
/// `esp_crosscore_int_send_yield`, its tail callee `esp_crosscore_int_send`, and the critical
/// section's `vPortEnterCritical`, `vPortExitCritical` and `vPortClearInterruptMaskFromISR`. The two
/// senders are `proved_may_stop` with `__assert_func`, by `vPortExitCritical` (their own call to it
/// is dead under `where c = 0`). Two runs, not one: the ten functions in one run took 61 s on the
/// development machine, the two sets 18 s and 19 s. Then, without Lean, `esp_crosscore_isr` (which
/// clears the same word) is refused at a call, not at its store. Needs Lean (see the tests above).
#[test]
fn safe_prove_proves_the_functions_of_the_opened_words() {
    const TEST: &str = "safe_prove_proves_the_functions_of_the_opened_words";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-opened");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    // (name, the head of its line after `proved (`, up to `theorem`)
    let set: [(&str, &str); 5] = [
        (
            "esp_cache_err_clear_active_err",
            "peripheral writes CACHE_L1_CACHE_ACS_FAIL_INT_CLR; ",
        ),
        ("panic_clear_active_interrupts", ""),
        (
            "spi_flash_encryption_hal_enable",
            "peripheral reads MSPI0_XTS_DESTINATION, HP_SYSTEM; peripheral writes MSPI0_XTS_DESTINATION, HP_SYSTEM; ",
        ),
        (
            "spi_flash_encryption_hal_destroy",
            "peripheral reads MSPI0_XTS_DESTROY; peripheral writes MSPI0_XTS_DESTROY; ",
        ),
        (
            "spi_flash_encryption_hal_enable_pseudo_rounds",
            "peripheral reads MSPI0_XTS_PSEUDO_ROUND_CONF; peripheral writes MSPI0_XTS_PSEUDO_ROUND_CONF; ",
        ),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    let mut args = vec!["safe", "prove", &elf as &str];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    for (n, report) in set {
        let head = format!("{n}: proved (closed set of {}: ", set.len());
        assert!(
            text.lines().any(|l| l.starts_with(&head)
                && l.contains(&format!("{report}theorem RV32Prove.set_esp_cache_err_clear_active_err.proved; axioms propext, Classical.choice, Quot.sound; "))),
            "{head}{report}\n{text}"
        );
    }
    // `spi_flash_encryption_hal_done`: the polling loops have no measure, and XTS_RELEASE
    // (MSPI0 + 0x350) stays denied (no Lean is run)
    let done = dir.path("done.ann");
    std::fs::write(
        &done,
        "#: fn spi_flash_encryption_hal_done []\n#:   out    a0: int\n#:   stack  0\n",
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "spi_flash_encryption_hal_done",
        "--ann",
        &done,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}{}", stderr(&out));
    for at in ["+0xe (0x40801ea4): [rank] ", "+0x30 (0x40801ec6): [rank] "] {
        assert!(text.contains(at), "{at}: {text}");
    }
    assert!(
        text.contains("+0x22 (0x40801eb8): [store] ")
            && text.contains("the 4-byte store at 1610621776 is not known to be apart from MSPI0_XTS_PHYSICAL_ADDRESS [0x60002348, 0x60002354), a block no store may write"),
        "{text}"
    );
    assert!(
        text.contains("spi_flash_encryption_hal_done: not proved (the Rust checker rejects it; Lean was not run)"),
        "{text}"
    );
    // U21c: the cross-core interrupt, (name, stops)
    let set: [(&str, bool); 5] = [
        ("esp_crosscore_int_send_yield", true),
        ("esp_crosscore_int_send", true),
        ("vPortEnterCritical", false),
        ("vPortExitCritical", true),
        ("vPortClearInterruptMaskFromISR", false),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    let mut args = vec!["safe", "prove", &elf as &str];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    for (n, stops) in set {
        let head = if stops {
            format!("{n}: proved_may_stop (stops __assert_func@0x40804036; closed set of 5: ")
        } else {
            format!("{n}: proved (closed set of 5: ")
        };
        assert!(
            text.lines().any(|l| l.starts_with(&head)
                && l.contains("theorem RV32Prove.set_esp_crosscore_int_send_yield.proved; axioms propext, Classical.choice, Quot.sound; ")),
            "{head}\n{text}"
        );
    }
    assert!(
        text.lines().any(|l| l.starts_with("esp_crosscore_int_send: ")
            && l.contains("; global reads reason; global writes reason; peripheral writes INTPRI_CPU_INTR_FROM_CPU_0; theorem ")),
        "{text}"
    );
    // the handler: refused at its call to vPortYieldFromISR, its store of 0 to the word accepted
    let isr = dir.path("isr.ann");
    std::fs::write(
        &isr,
        "#: fn esp_crosscore_isr [a]\n#:   in     a0: int(a)\n#:   global reason rw\n#:   stack  64\n",
    )
    .unwrap();
    let mut args = vec![
        "safe",
        "check",
        &elf as &str,
        "--function",
        "esp_crosscore_isr",
        "--ann",
        &isr,
    ];
    for ((n, _), a) in set.iter().zip(&anns).skip(2) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}{}", stderr(&out));
    assert!(
        text.contains("esp_crosscore_isr: REJECTED esp_crosscore_isr+0x26 (0x40801c5a): [call] the call goes to `vPortYieldFromISR`"),
        "{text}"
    );
    assert!(!text.contains("[store]"), "{text}");
}

/// U18c: stores the narrowed `ioDeny` still refuses, through the same fields with another value:
/// PAU's REGDMA link addresses (`pau_hal_set_regdma_entry_link_addr`), MODEM_LPCON + 0x24 (its
/// reset register), MODEM_SYSCON + 0x10 (its reset register) and a word of PSARM_MEM_MONITOR. Each
/// message names the denied range. Status 1, and Lean is not needed.
#[test]
fn safe_prove_refuses_stores_the_deny_list_keeps() {
    let elf = fixture_elf();
    let dir = Scratch::new("refuse-deny");
    let read = |n: &str| std::fs::read_to_string(fixture_ann(n)).unwrap();
    let edit = |n: &str, from: &str, to: &str| {
        let t = read(n);
        assert!(t.contains(from), "{n}: {from}");
        t.replacen(from, to, 1)
    };
    let pau = "#: fn pau_hal_set_regdma_entry_link_addr [h, l]\n#:   in     a0: int(h)\n#:   in     a1: int(l)\n#:   borrow h ↦ bytes[4] ro {0: int(0x60093000)}\n#:   borrow l ↦ bytes[12] ro\n#:   where  4 ∣ h ∧ 4 ∣ l\n#:   stack  0\n";
    let coex = "modem_clock_coex_configure";
    let fe = "modem_clock_hal_enable_modem_common_fe_clock";
    let cases: [(&str, String, &str); 4] = [
        (
            "pau_hal_set_regdma_entry_link_addr",
            pau.to_string(),
            "+0x4 (0x420084e6): [store] there is no borrowed read-write byte range; and it is not a word of the peripheral window a store may write: the 4-byte store at 1611214860 is not known to be apart from PAU [0x60093000, 0x60095000)",
        ),
        (
            coex,
            edit(coex, "4: int(0x600AF000)", "4: int(0x600AF00C)"),
            "is not known to be apart from MODEM_LPCON_CLK_CONF_FORCE_ON [0x600af01c, 0x600af800)",
        ),
        (
            fe,
            edit(fe, "0: int(0x600A9C00)", "0: int(0x600A9BFC)"),
            "is not known to be apart from MODEM_SYSCON_CLK_CONF_FORCE_ON [0x600a9c08, 0x600a9c14)",
        ),
        (
            fe,
            edit(fe, "0: int(0x600A9C00)", "0: int(0x6001A000)"),
            "is not known to be apart from PSARM_MEM_MONITOR [0x6001a000, 0x6001b000)",
        ),
    ];
    for (i, (name, text, want)) in cases.iter().enumerate() {
        let ann = dir.path(&format!("{i}.ann"));
        std::fs::write(&ann, text).unwrap();
        let out = nc(&[
            "safe",
            "prove",
            &elf as &str,
            "--function",
            name,
            "--ann",
            &ann,
        ]);
        let all = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{i}: {all}{}", stderr(&out));
        assert!(all.contains(&format!("{name}: REJECTED")), "{i}: {all}");
        assert!(all.contains(want), "{i}: {all}");
        assert!(!all.contains(": proved ("), "{i}: {all}");
    }
}

/// The functions `scripts/rv32/coverage.py` found provable, proved by hand and run here: four
/// leaves given as one closed set (a set need not be connected, and one Lean run costs far less than
/// four), `__esp_sys_init_fn_init_libc_stdio` with its callee, and three leaves that need the U10
/// arithmetic rules (`lui` and `sltu` with the exit fact `0 <= r <= 1`, `mul` by a constant and `srli`
/// with `0 <= r < 2^14`, `sub`), the U11 functions, and the U12 tail calls with their targets. Every
/// line `proved`, status 0, no assumed callee. Needs Lean (see the tests above).
#[test]
fn safe_prove_proves_the_surveyed_firmware_functions() {
    const TEST: &str = "safe_prove_proves_the_surveyed_firmware_functions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-survey");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let sets: [&[&str]; 4] = [
        // U25c: the seek callback in the standard streams' initial tables.
        &["lseek", "_lseek_r", "__errno"],
        &[
            "regdma_link_get_next_continuous_wrapper",
            "regdma_link_update_branch_continuous_next_wrapper",
            "systimer_ticks_to_us",
            "spi_flash_chip_winbond_probe",
            // U13: a call to `__assert_func` behind a `bgeu` (`assert(x <= N)`); the other five
            // `pmu_*_param_default` have the same shape (docs/rv32/u13-branch-facts.md)
            "esp_mspi_get_io",
            "pmu_hp_system_power_param_default",
            "pmu_hp_system_clock_param_default",
            // U14c: stores to the peripheral window (HP_SYSTEM, LP_AON)
            "spi_flash_encryption_hal_disable",
            "esp_reset_reason_set_hint",
        ],
        &[
            "__esp_sys_init_fn_init_libc_stdio",
            "esp_libc_init_global_stdio",
            // U12: a call, then a tail call (`jal x0`) after the frame is torn down
            "flash_init_state",
            "spi_flash_init_chip_state",
            "mspi_timing_flash_tuning",
            // U14b: loads from the peripheral window (BUS_MONITOR, EFUSE0); the callee of
            // get_act_lp_dbias reads one register twice
            "esp_hw_stack_guard_get_pc",
            "efuse_hal_get_minor_chip_version",
            "get_act_lp_dbias",
            "efuse_hal_blk_version",
        ],
        &[
            "esp_ptr_byte_accessible",
            "__log10Pow2",
            "s_compare_reserved_regions",
            // U11: a call to `__assert_func` on a path the entry constraint rules out
            "check_lock_nonzero",
            "regdma_link_get_config_mode",
            "esp_partition_get",
            // U12: tail calls by `c.j` and by `auipc t1` + `jalr x0` (into esp_ptr_byte_accessible)
            "xPortCheckValidTCBMem",
            "xPortcheckValidStackMem",
            "xPortCheckValidListMem",
            "esp_efuse_check_errors",
            "esp_efuse_utility_check_errors",
        ],
    ];
    for names in sets {
        let anns: Vec<String> = names.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str];
        for (n, a) in names.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let ledger = dir.path(&format!("{}.ledger.json", names[0]));
        args.extend(["--ledger", &ledger]);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), names.len(), "{text}");
        for (n, line) in names.iter().zip(&lines) {
            assert!(
                line.starts_with(&format!("{n}: proved (closed set of {}: ", names.len())),
                "{line}"
            );
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
        assert!(
            !text.contains("checked") && !text.contains("NOT PROVED"),
            "{text}"
        );
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let fs = led["files"][0]["functions"].as_array().unwrap();
        assert_eq!(fs.len(), names.len());
        for (f, n) in fs.iter().zip(names) {
            assert_eq!(f["name"], *n);
            assert_eq!(f["status"], "proved", "{f}");
            assert_eq!(f["evidence"]["callees_assumed"], serde_json::json!([]));
        }
    }
}

/// U15a: functions that name globals with `global SYM ro|rw` (docs/rv32/u15-globals-design.md). The
/// bytes of each are shared: the theorem lets them change after every step. `xTaskGetTickCount` reads
/// `xTickCount`, which the tick interrupt writes; `vTaskSuspendAll` reads and writes one global,
/// `vPortYieldFromISR` writes two; `charge_pump_init` reads a 1-byte global and calls
/// `efuse_hal_blk_version`, which names none (`VerifiedImg.call_widen`). Needs Lean.
#[test]
fn safe_prove_proves_functions_that_name_globals() {
    const TEST: &str = "safe_prove_proves_functions_that_name_globals";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-globals");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    // each function with the report of the globals it reads and writes (unit U15d), just before the
    // peripheral blocks and the theorem
    let sets: [&[(&str, &str)]; 4] = [
        &[("xTaskGetTickCount", "global reads xTickCount; ")],
        &[(
            "vTaskSuspendAll",
            "global reads uxSchedulerSuspended; global writes uxSchedulerSuspended; ",
        )],
        &[(
            "vPortYieldFromISR",
            "global writes port_xSchedulerRunning, xPortSwitchFlag; ",
        )],
        &[
            (
                "charge_pump_init",
                "global reads pvt_pump_enable_flag; peripheral reads PVT; peripheral writes PVT; ",
            ),
            ("efuse_hal_blk_version", "; peripheral reads EFUSE0; "),
        ],
    ];
    let dir = Scratch::new("prove-globals-rows");
    for set in sets {
        let names: Vec<&str> = set.iter().map(|(n, _)| *n).collect();
        let anns: Vec<String> = names.iter().map(|n| fixture_ann(n)).collect();
        let rows = dir.path(&format!("{}.jsonl", names[0]));
        let ledger = dir.path(&format!("{}.ledger.json", names[0]));
        let mut args = vec![
            "safe",
            "prove",
            &elf as &str,
            "--out",
            &rows,
            "--ledger",
            &ledger,
        ];
        for (n, a) in names.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), names.len(), "{text}");
        for ((n, note), line) in set.iter().zip(&lines) {
            assert!(line.starts_with(&format!("{n}: proved (")), "{line}");
            assert!(line.contains(&format!("{note}theorem ")), "{line}");
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
        // the rows and the ledger carry the same report
        let rows: Vec<serde_json::Value> = std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let fs = led["files"][0]["functions"].as_array().unwrap();
        assert!(
            led["meaning"]
                .as_str()
                .unwrap()
                .contains("globals: the global variables")
        );
        if names[0] == "vTaskSuspendAll" {
            let want = serde_json::json!({
                "reads": ["uxSchedulerSuspended"],
                "writes": ["uxSchedulerSuspended"],
            });
            assert_eq!(rows[0]["globals"], want, "{}", rows[0]);
            assert_eq!(fs[0]["globals"], want, "{}", fs[0]);
        }
        if names[0] == "charge_pump_init" {
            let none = serde_json::json!({ "reads": [], "writes": [] });
            assert_eq!(rows[1]["globals"], none, "{}", rows[1]);
        }
    }
}

/// U15b: callees that borrow global variables, covered by their callers' `global` lines. Three
/// closed sets of tail calls (`spi_flash_op_lock` to `vTaskSuspendAll`, which writes
/// `uxSchedulerSuspended`; `main_flash_op_status` to `spi_flash_set_erasing_flag`, which writes
/// `flash_erasing`; `spi_flash_cache_enabled` three deep to `s_get_cache_state`, which reads `ctx`)
/// are `proved`, and `spi_flash_op_lock` with `vTaskSuspendAll` assumed is `proved_assuming`. Needs
/// Lean.
#[test]
fn safe_prove_proves_callers_of_callees_that_name_globals() {
    const TEST: &str = "safe_prove_proves_callers_of_callees_that_name_globals";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-callee-globals");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let sets: [&[&str]; 3] = [
        &["spi_flash_op_lock", "vTaskSuspendAll"],
        &["main_flash_op_status", "spi_flash_set_erasing_flag"],
        &[
            "spi_flash_cache_enabled",
            "cache_hal_is_cache_enabled",
            "s_get_cache_state",
        ],
    ];
    for names in sets {
        let anns: Vec<String> = names.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str];
        for (n, a) in names.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), names.len(), "{text}");
        for (n, line) in names.iter().zip(&lines) {
            assert!(line.starts_with(&format!("{n}: proved (")), "{line}");
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
    }
    let lock = fixture_ann("spi_flash_op_lock");
    let assumed = format!("vTaskSuspendAll={}", fixture_ann("vTaskSuspendAll"));
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "spi_flash_op_lock",
        "--ann",
        &lock,
        "--assume",
        &assumed,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("spi_flash_op_lock: proved_assuming (assumes vTaskSuspendAll@0x4200c09c: fn vTaskSuspendAll [] borrow 1082167296 ↦ bytes[4] rw stack 0; "),
        "{text}"
    );
    assert!(
        text.contains("axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
}

/// U15b: a caller that does not cover its callee's global variable is a `[call]` rejection of the
/// Rust checker. At a tail call: the global not held, held read-only for a read-write one, held only
/// in part, the same with the callee assumed, and an assumed callee whose two global variables
/// overlap while one is read-write. At an ordinary call (`jal ra`): held read-only for a read-write
/// one, and not held.
#[test]
fn safe_check_refuses_uncovered_callee_globals() {
    let elf = fixture_elf();
    let dir = Scratch::new("check-callee-globals");
    let lock = std::fs::read_to_string(fixture_ann("spi_flash_op_lock")).unwrap();
    let susp = fixture_ann("vTaskSuspendAll");
    let line = "global uxSchedulerSuspended rw";
    let overlap = dir.path("overlap.ann");
    std::fs::write(
        &overlap,
        "#: fn vTaskSuspendAll []\n#:   borrow 1082167296 ↦ bytes[4] rw\n#:   borrow 1082167298 ↦ bytes[4] ro\n#:   stack  0\n",
    )
    .unwrap();
    let cases: [(&str, String, Option<&str>, &str); 5] = [
        (
            "not held",
            lock.replacen(&format!("#:   {line}\n"), "", 1),
            None,
            "this function borrows no global variable that holds it",
        ),
        (
            "read-only",
            lock.replacen(line, "global uxSchedulerSuspended ro", 1),
            None,
            "this function borrows it read-only only",
        ),
        (
            "in part",
            lock.replacen(line, "borrow 1082167296 ↦ bytes[2] rw", 1),
            None,
            "covers it only in part",
        ),
        (
            "not held, assumed",
            lock.replacen(&format!("#:   {line}\n"), "", 1),
            Some(&susp),
            "this function borrows no global variable that holds it",
        ),
        (
            "overlapping globals, assumed",
            lock.replacen(line, "borrow 1082167296 ↦ bytes[8] rw", 1),
            Some(&overlap),
            "overlap and one of them is read-write",
        ),
    ];
    for (what, text, assumed, msg) in &cases {
        let ann = dir.path("caller.ann");
        std::fs::write(&ann, text).unwrap();
        let mut args = vec![
            "safe",
            "check",
            &elf as &str,
            "--function",
            "spi_flash_op_lock",
            "--ann",
            &ann,
        ];
        let a;
        match assumed {
            Some(f) => {
                a = format!("vTaskSuspendAll={f}");
                args.extend(["--assume", &a]);
            }
            None => args.extend(["--function", "vTaskSuspendAll", "--ann", &susp]),
        }
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{what}: {all}");
        assert!(
            all.contains(
                "spi_flash_op_lock: REJECTED spi_flash_op_lock+0x0 (0x420007c4): [call] a tail call"
            ) && all.contains(msg),
            "{what}: {all}"
        );
    }
    // an ordinary call (`jal ra`): charge_pump_init holds `pvt_pump_enable_flag` read-only
    let blk = std::fs::read_to_string(fixture_ann("efuse_hal_blk_version")).unwrap();
    let pump = fixture_ann("charge_pump_init");
    for (g, msg) in [
        (
            "pvt_pump_enable_flag rw",
            "this function borrows it read-only only",
        ),
        (
            "xTickCount ro",
            "this function borrows no global variable that holds it",
        ),
    ] {
        let ann = dir.path("callee.ann");
        std::fs::write(
            &ann,
            blk.replacen(
                "#: fn efuse_hal_blk_version []\n",
                &format!("#: fn efuse_hal_blk_version []\n#:   global {g}\n"),
                1,
            ),
        )
        .unwrap();
        let out = nc(&[
            "safe",
            "check",
            &elf,
            "--function",
            "charge_pump_init",
            "--ann",
            &pump,
            "--function",
            "efuse_hal_blk_version",
            "--ann",
            &ann,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{g}: {all}");
        assert!(
            all.contains("charge_pump_init: REJECTED charge_pump_init+0x4 (0x40803366): [call] the callee `efuse_hal_blk_version` touches a global variable")
                && all.contains(msg)
                && !all.contains("a tail call"),
            "{g}: {all}"
        );
    }
}

/// U15c: functions that reach global variables from gp. Each says what gp holds,
/// `in gp: int(__global_pointer$)`, read from the ELF. `modem_clock_device_context`, `instance`,
/// `esp_register_shutdown_handler` (a loop) and `esp_flash_app_enable_os_functions` (with an argument
/// buffer) are `proved` alone. `MODEM_CLOCK_instance` calls `modem_clock_device_context`, whose `in gp`
/// the call checks: a closed set, and `proved_assuming` with that callee assumed. Needs Lean.
#[test]
fn safe_prove_proves_functions_with_gp_relative_globals() {
    const TEST: &str = "safe_prove_proves_functions_with_gp_relative_globals";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-gp");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let sets: [&[&str]; 5] = [
        &["modem_clock_device_context"],
        &["instance"],
        &["esp_register_shutdown_handler"],
        &["esp_flash_app_enable_os_functions"],
        &[
            "MODEM_CLOCK_instance",
            "modem_clock_device_context",
            "modem_clock_domain_icg_config",
        ],
    ];
    for names in sets {
        let anns: Vec<String> = names.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str];
        for (n, a) in names.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), names.len(), "{text}");
        for (n, line) in names.iter().zip(&lines) {
            assert!(line.starts_with(&format!("{n}: proved (")), "{line}");
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
    }
    let inst = fixture_ann("MODEM_CLOCK_instance");
    let icg = fixture_ann("modem_clock_domain_icg_config");
    let assumed = format!(
        "modem_clock_device_context={}",
        fixture_ann("modem_clock_device_context")
    );
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "MODEM_CLOCK_instance",
        "--ann",
        &inst,
        "--function",
        "modem_clock_domain_icg_config",
        "--ann",
        &icg,
        "--assume",
        &assumed,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("MODEM_CLOCK_instance: proved_assuming (assumes modem_clock_device_context@0x40801510: fn modem_clock_device_context [] in gp: int(1082161924) borrow 1082161344 ↦ bytes[60] rw out a0: int stack 0; "),
        "{text}"
    );
}

/// U15c: what gp holds is a fact only where the signature says it (`in gp`). A caller that does not
/// say it, or says another value, cannot call a callee that does: a `[call]` rejection at a tail call
/// (the callee proved in the set or assumed) and at an ordinary call. The callees are fixtures given
/// an `in gp` they do not need; with the same clause in the caller the tail call is checked. A wrong
/// value in a function's own clause puts its gp-relative load outside the object (`[load]`).
#[test]
fn safe_check_refuses_a_call_without_the_callees_gp() {
    let elf = fixture_elf();
    let dir = Scratch::new("check-gp");
    let gp = "#:   in     gp: int(__global_pointer$)\n";
    let with_gp = |name: &str, head: &str| {
        let text = std::fs::read_to_string(fixture_ann(name)).unwrap();
        assert!(text.contains(head), "{name}");
        text.replacen(head, &format!("{head}{gp}"), 1)
    };
    let susp = dir.path("vTaskSuspendAll.ann");
    std::fs::write(
        &susp,
        with_gp("vTaskSuspendAll", "#: fn vTaskSuspendAll []\n"),
    )
    .unwrap();
    let lock = std::fs::read_to_string(fixture_ann("spi_flash_op_lock")).unwrap();
    let lock_wrong = with_gp("spi_flash_op_lock", "#: fn spi_flash_op_lock []\n").replacen(
        "__global_pointer$",
        "1082161928",
        1,
    );
    let lock_gp = with_gp("spi_flash_op_lock", "#: fn spi_flash_op_lock []\n");
    let tail = "spi_flash_op_lock: REJECTED spi_flash_op_lock+0x0 (0x420007c4): [call] a tail call";
    let cases: [(&str, &str, bool, Option<&str>); 4] = [
        (
            "no in gp",
            &lock,
            false,
            Some(
                "gp is gp0 at the jump, the callee `vTaskSuspendAll` needs 1082161924 (mod 2^32); gp keeps its entry value here",
            ),
        ),
        (
            "no in gp, assumed",
            &lock,
            true,
            Some("gp is gp0 at the jump, the callee `vTaskSuspendAll` needs 1082161924"),
        ),
        (
            "another value",
            &lock_wrong,
            false,
            Some("gp is gp0 at the jump, the callee `vTaskSuspendAll` needs 1082161924"),
        ),
        ("the same value", &lock_gp, false, None),
    ];
    for (what, text, assume, msg) in cases {
        let ann = dir.path("caller.ann");
        std::fs::write(&ann, text).unwrap();
        let mut args = vec![
            "safe",
            "check",
            &elf as &str,
            "--function",
            "spi_flash_op_lock",
            "--ann",
            &ann,
        ];
        let a = format!("vTaskSuspendAll={susp}");
        if assume {
            args.extend(["--assume", &a]);
        } else {
            args.extend(["--function", "vTaskSuspendAll", "--ann", &susp]);
        }
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        match msg {
            Some(msg) => {
                assert_eq!(out.status.code(), Some(1), "{what}: {all}");
                assert!(all.contains(tail) && all.contains(msg), "{what}: {all}");
            }
            None => {
                assert_eq!(out.status.code(), Some(0), "{what}: {all}");
                assert!(
                    all.contains("spi_flash_op_lock: checked ("),
                    "{what}: {all}"
                );
            }
        }
    }
    // an ordinary call (`jal ra`): charge_pump_init says nothing of gp
    let blk = dir.path("efuse_hal_blk_version.ann");
    std::fs::write(
        &blk,
        with_gp("efuse_hal_blk_version", "#: fn efuse_hal_blk_version []\n"),
    )
    .unwrap();
    let pump = fixture_ann("charge_pump_init");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "charge_pump_init",
        "--ann",
        &pump,
        "--function",
        "efuse_hal_blk_version",
        "--ann",
        &blk,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains("charge_pump_init: REJECTED charge_pump_init+0x4 (0x40803366): [call] gp is gp0 at the call, the callee `efuse_hal_blk_version` needs 1082161924"),
        "{all}"
    );
    // a wrong value in the function's own clause: the last word it reads is past `s_retention`
    let inst = dir.path("instance.ann");
    std::fs::write(
        &inst,
        std::fs::read_to_string(fixture_ann("instance"))
            .unwrap()
            .replacen("gp: int(__global_pointer$)", "gp: int(1082161928)", 1),
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "instance",
        "--ann",
        &inst,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains("instance: REJECTED instance+0x12 (0x420038d8): [load]"),
        "{all}"
    );
}

/// U15a: what a `global` line may not name, and the borrows at a fixed address that are not constant
/// ranges, are refused as annotations (status 3) before any checking; a store to a global named
/// `ro` is a `[store]` rejection.
#[test]
fn safe_check_refuses_bad_global_lines() {
    let elf = fixture_elf();
    let dir = Scratch::new("check-globals");
    let tick = std::fs::read_to_string(fixture_ann("xTaskGetTickCount")).unwrap();
    let mspi = std::fs::read_to_string(fixture_ann("esp_mspi_get_io")).unwrap();
    let susp = std::fs::read_to_string(fixture_ann("vTaskSuspendAll")).unwrap();
    let cases: [(&str, &str, String, &str); 7] = [
        (
            "rw in flash",
            "esp_mspi_get_io",
            mspi.replacen("s_mspi_io_num_default ro", "s_mspi_io_num_default rw", 1),
            "is in .flash.rodata, which is not writable",
        ),
        (
            "a function symbol",
            "xTaskGetTickCount",
            tick.replacen("global xTickCount ro", "global xTaskGetTickCount ro", 1),
            "is not a data object",
        ),
        (
            "no such symbol",
            "xTaskGetTickCount",
            tick.replacen("global xTickCount ro", "global no_such_global ro", 1),
            "no symbol named no_such_global",
        ),
        (
            "size 0",
            "xTaskGetTickCount",
            tick.replacen(
                "global xTickCount ro",
                "global rv_core_critical_regs_frame ro",
                1,
            ),
            "has size 0",
        ),
        (
            "no mode",
            "xTaskGetTickCount",
            tick.replacen("global xTickCount ro", "global xTickCount", 1),
            "the mode is `ro` or `rw`",
        ),
        (
            "a pinned parameter",
            "esp_mspi_get_io",
            mspi.replacen("fn esp_mspi_get_io [x]", "fn esp_mspi_get_io [x, t]", 1)
                .replacen(
                    "global s_mspi_io_num_default ro",
                    "borrow t ↦ bytes[6] ro",
                    1,
                )
                .replacen("where  0 ≤ x", "where  t = 1107369612 ∧ 0 ≤ x", 1),
            "fixes this borrow's base to one address",
        ),
        (
            "a fixed address with a variable length",
            "xTaskGetTickCount",
            tick.replacen("fn xTaskGetTickCount []", "fn xTaskGetTickCount [n]", 1)
                .replacen("global xTickCount ro", "borrow 1082167332 ↦ bytes[n] ro", 1),
            "a borrow at a fixed address needs a constant length",
        ),
    ];
    for (what, f, text, msg) in &cases {
        let ann = dir.path("bad.ann");
        std::fs::write(&ann, text).unwrap();
        let out = nc(&["safe", "check", &elf, "--function", f, "--ann", &ann]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(3), "{what}: {all}");
        assert!(
            all.contains("[annotation]") && all.contains(msg),
            "{what}: {all}"
        );
    }
    let ann = dir.path("ro.ann");
    std::fs::write(
        &ann,
        susp.replacen("uxSchedulerSuspended rw", "uxSchedulerSuspended ro", 1),
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "vTaskSuspendAll",
        "--ann",
        &ann,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains("vTaskSuspendAll: REJECTED vTaskSuspendAll+0xa (0x4200c0a6): [store]"),
        "{all}"
    );
}

/// A tail call (U12) to a function that is not in the closed set is refused by the Rust checker,
/// before Lean, and names the function to add; with it added the set is `checked`.
#[test]
fn safe_check_refuses_a_tail_call_outside_the_set() {
    let elf = fixture_elf();
    let tcb = fixture_ann("xPortCheckValidTCBMem");
    for cmd in ["check", "prove"] {
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "xPortCheckValidTCBMem",
            "--ann",
            &tcb,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{cmd}: {all}");
        assert!(
            all.contains("xPortCheckValidTCBMem: REJECTED xPortCheckValidTCBMem+0x0 (0x420057bc): [call] a tail call (a jump without link out of the function): the call goes to `xPortCheckValidListMem` (0x420057a2), which is not in the closed set: add `--function xPortCheckValidListMem --ann FILE.ann`"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains(": proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
    }
    let list = fixture_ann("xPortCheckValidListMem");
    let acc = fixture_ann("esp_ptr_byte_accessible");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "xPortCheckValidTCBMem",
        "--ann",
        &tcb,
        "--function",
        "xPortCheckValidListMem",
        "--ann",
        &list,
        "--function",
        "esp_ptr_byte_accessible",
        "--ann",
        &acc,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert_eq!(
        text.lines().filter(|l| l.contains(": checked (")).count(),
        3,
        "{text}"
    );
}

/// A call that is never made (U11): `check_lock_nonzero` calls `__assert_func` only when a0 is 0.
/// Without the bounds of the word in the entry constraint the path may be taken; an entry
/// constraint that contradicts itself (every path dead) is refused by the witness search
/// (`pre_sat`), so a dead path does not make a vacuous `proved`.
/// U13: `esp_mspi_get_io`'s `assert(io <= 5)` is a `bgeu`, whose fact holds only of an operand in
/// `[0, 2^32)`. Without `0 ≤ x` (x = -1 is the word 0xffffffff, which the `bgeu` does not take) or
/// with a signed range, the call to `__assert_func` may be made.
/// (U20b) A call to `__assert_func` that may be made ends its path (a stop), so the path is
/// checked: its 16-byte frame is not in `stack 0` (`[sp]`), and Lean is not run.
#[test]
fn safe_prove_refuses_an_assert_whose_comparison_gives_no_fact() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-cmp");
    let good = std::fs::read_to_string(fixture_ann("esp_mspi_get_io")).unwrap();
    let pre = "where  0 ≤ x ∧ x ≤ 5";
    assert!(good.contains(pre));
    for (what, to) in [
        ("x ≤ 5 alone", "where  x ≤ 5"),
        ("a signed range", "where  -3 ≤ x ∧ x ≤ 5"),
    ] {
        let ann = dir.path("cmp.ann");
        std::fs::write(&ann, good.replacen(pre, to, 1)).unwrap();
        for cmd in ["check", "prove"] {
            let out = nc(&[
                "safe",
                cmd,
                &elf,
                "--function",
                "esp_mspi_get_io",
                "--ann",
                &ann,
            ]);
            let all = format!("{}{}", stdout(&out), stderr(&out));
            assert_eq!(out.status.code(), Some(1), "{what}, {cmd}: {all}");
            assert!(
                all.contains("esp_mspi_get_io: REJECTED esp_mspi_get_io+0x6 (0x42000bfc): [sp] sp would be 16 below the entry sp; the signature allows `stack 0`"),
                "{what}, {cmd}: {all}"
            );
            assert!(
                !all.contains(": proved") && !all.contains(": checked"),
                "{what}, {cmd}: {all}"
            );
        }
    }
}

#[test]
fn safe_prove_refuses_a_call_to_a_noreturn_function_that_may_be_made() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-noreturn");
    let good = std::fs::read_to_string(fixture_ann("check_lock_nonzero")).unwrap();
    for (what, to) in [
        ("p ≠ 0 (p = 2^32 is a model)", "where  p ≠ 0"),
        ("no entry constraint", "where  true"),
    ] {
        let ann = dir.path("ne.ann");
        std::fs::write(&ann, good.replacen("where  0 < p ∧ p < 2^32", to, 1)).unwrap();
        for cmd in ["check", "prove"] {
            let out = nc(&[
                "safe",
                cmd,
                &elf,
                "--function",
                "check_lock_nonzero",
                "--ann",
                &ann,
            ]);
            let all = format!("{}{}", stdout(&out), stderr(&out));
            assert_eq!(out.status.code(), Some(1), "{what}, {cmd}: {all}");
            assert!(
                all.contains("check_lock_nonzero: REJECTED check_lock_nonzero+0x2 (0x408015c2): [sp] sp would be 16 below the entry sp; the signature allows `stack 0`"),
                "{what}, {cmd}: {all}"
            );
            assert!(
                !all.contains(": proved") && !all.contains(": checked"),
                "{what}, {cmd}: {all}"
            );
        }
    }
    let ann = dir.path("contradiction.ann");
    std::fs::write(
        &ann,
        good.replacen("where  0 < p ∧ p < 2^32", "where  0 < p ∧ p < 0", 1),
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "check_lock_nonzero",
        "--ann",
        &ann,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains(
            "check_lock_nonzero: REJECTED [sig] the precondition has no satisfying assignment found"
        ),
        "{all}"
    );
    assert!(!all.contains(": proved"), "{all}");
}

/// What is refused without Lean: a call to a function that is not in the set (the message names
/// it, status 1), options that do not pair up, a function twice.
#[test]
fn safe_check_and_prove_refuse_a_call_outside_the_set() {
    let elf = fixture_elf();
    let (rt, callee) = (
        fixture_ann("realtime_getres"),
        fixture_ann("esp_system_get_time_resolution"),
    );
    for cmd in ["check", "prove"] {
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "realtime_getres",
            "--ann",
            &rt,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{cmd}: {all}");
        assert!(
            all.contains("realtime_getres: REJECTED realtime_getres+0x16 (0x420058b2): [call] the call goes to `esp_system_get_time_resolution` (0x408002c4), which is not in the closed set: add `--function esp_system_get_time_resolution"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains(": proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
        // two functions and one annotation
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "realtime_getres",
            "--function",
            "esp_system_get_time_resolution",
            "--ann",
            &rt,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(3), "{cmd}: {all}");
        assert!(
            all.contains("give each --function SYM its own --ann"),
            "{cmd}: {all}"
        );
        // a function twice
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "esp_system_get_time_resolution",
            "--ann",
            &callee,
            "--function",
            "esp_system_get_time_resolution",
            "--ann",
            &callee,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{cmd}: {all}");
        assert!(
            all.contains("REJECTED [set] `esp_system_get_time_resolution` is named twice"),
            "{cmd}: {all}"
        );
    }
    // with the callee the Rust checker accepts the set (status 0, a line each)
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "realtime_getres",
        "--ann",
        &rt,
        "--function",
        "esp_system_get_time_resolution",
        "--ann",
        &callee,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(text.starts_with("realtime_getres: checked ("), "{text}");
    assert!(
        text.contains("\nesp_system_get_time_resolution: checked ("),
        "{text}"
    );
}

/// A callee whose contract is assumed (unit U9c): `realtime_getres` is proved with
/// `esp_system_get_time_resolution` named by `--assume`, so its bytes are in the image but nothing
/// proves them. The result is `proved_assuming`, the output and the ledger list the assumption, and
/// the module states the hypothesis. A tail call (U12) may go to an assumed callee too. Needs Lean.
#[test]
fn safe_prove_assuming_a_callee_says_proved_assuming() {
    const TEST: &str = "safe_prove_assuming_a_callee_says_proved_assuming";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-assuming");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let (rt, callee) = (
        fixture_ann("realtime_getres"),
        fixture_ann("esp_system_get_time_resolution"),
    );
    let assume = format!("esp_system_get_time_resolution={callee}");
    // the Rust checker says what it assumed
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "realtime_getres",
        "--ann",
        &rt,
        "--assume",
        &assume,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("realtime_getres: checked (") && text.contains("; assumes esp_system_get_time_resolution@0x408002c4: fn esp_system_get_time_resolution [] out a0: int(1000) stack 0)"),
        "{text}"
    );
    let ledger = dir.path("assuming.ledger.json");
    let rows = dir.path("rows.jsonl");
    let logs = dir.path("logs");
    std::fs::create_dir_all(&logs).unwrap();
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "realtime_getres",
        "--ann",
        &rt,
        "--assume",
        &assume,
        "--ledger",
        &ledger,
        "--out",
        &rows,
        "--log-dir",
        &logs,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("realtime_getres: proved_assuming (assumes esp_system_get_time_resolution@0x408002c4: fn esp_system_get_time_resolution [] out a0: int(1000) stack 0; "),
        "{text}"
    );
    assert!(
        text.contains("theorem RV32Prove.set_realtime_getres.proved; axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
    assert!(!text.contains(": proved ("), "not plain `proved`: {text}");
    // the module the kernel checked: the hypothesis, in the theorem statements
    let module =
        std::fs::read_to_string(Path::new(&logs).join("rv32_set_realtime_getres.lean")).unwrap();
    assert_eq!(module.matches("{ base := 0x").count(), 2, "two segments");
    let hyp = "(hA : ∀ p ∈ assumed, NoCompiler.RV32.Meets code p.2.2 p.1 T p.2.1)";
    assert_eq!(module.matches(hyp).count(), 3, "meets_0, proved_0, proved");
    assert!(module.contains(
        "theorem chk : NoCompiler.RV32.Prog.okA code assumed prog = true := by decide +kernel"
    ));
    assert!(module.contains("(0x408002c4#32, asig_0, [(0x408002c4#32, 6)])"));
    assert!(!module.contains("sorry") && !module.contains("native_decide"));
    // the ledger: `proved_assuming`, the assumption listed, nothing proved with it
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    let f = &led["files"][0]["functions"][0];
    assert_eq!(f["status"], "proved_assuming", "{f}");
    assert_eq!(f["kernel"]["result"], "proved_assuming");
    assert_eq!(
        f["evidence"]["callees_assumed"],
        serde_json::json!([{
            "name": "esp_system_get_time_resolution",
            "address": "0x408002c4",
            "signature": "fn esp_system_get_time_resolution [] out a0: int(1000) stack 0",
            "bytes": 6
        }])
    );
    assert_eq!(f["evidence"]["callees_proved"], serde_json::json!([]));
    assert!(
        f["evidence"]["theorem"]
            .as_str()
            .unwrap()
            .contains("if (hA : ∀ p ∈ assumed, Meets code p.2.2 p.1 T p.2.1)"),
        "{f}"
    );
    let rows = std::fs::read_to_string(&rows).unwrap();
    let row: serde_json::Value = serde_json::from_str(rows.lines().next().unwrap()).unwrap();
    assert_eq!(row["result"], "proved_assuming");
    assert_eq!(row["assumes"][0]["name"], "esp_system_get_time_resolution");
    // a tail call (U12) to an assumed callee: `esp_efuse_check_errors` is `c.j` to its callee
    let (ef, eu) = (
        fixture_ann("esp_efuse_check_errors"),
        fixture_ann("esp_efuse_utility_check_errors"),
    );
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "esp_efuse_check_errors",
        "--ann",
        &ef,
        "--assume",
        &format!("esp_efuse_utility_check_errors={eu}"),
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("esp_efuse_check_errors: proved_assuming (assumes esp_efuse_utility_check_errors@0x420002bc: ")
            && text.contains("axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
}

/// A callee that reads the peripheral window can be assumed (unit U14d): `get_act_hp_dbias` with
/// `efuse_hal_blk_version` (two `lw` of the EFUSE0 word 0x600b484c) named by `--assume` is
/// `proved_assuming`; the model has a step for the reads (U14a), so the hypothesis can hold, and the
/// closed set of the two proves it for the same bytes (`TypedTests/RV32IoAssume.lean` discharges it).
/// Needs Lean.
#[test]
fn safe_prove_assumes_a_callee_that_reads_the_peripheral_window() {
    const TEST: &str = "safe_prove_assumes_a_callee_that_reads_the_peripheral_window";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-assuming-io");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let (hp, blk) = (
        fixture_ann("get_act_hp_dbias"),
        fixture_ann("efuse_hal_blk_version"),
    );
    let ledger = dir.path("ledger.json");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "get_act_hp_dbias",
        "--ann",
        &hp,
        "--assume",
        &format!("efuse_hal_blk_version={blk}"),
        "--ledger",
        &ledger,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("get_act_hp_dbias: proved_assuming (assumes efuse_hal_blk_version@0x408006ba: fn efuse_hal_blk_version [] out a0: int(r) where 0 ≤ r ∧ r ≤ 307 stack 0; peripheral reads EFUSE0; ")
            && text.contains("theorem RV32Prove.set_get_act_hp_dbias.proved; axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    let f = &led["files"][0]["functions"][0];
    assert_eq!(f["status"], "proved_assuming", "{f}");
    assert_eq!(
        f["evidence"]["callees_assumed"][0]["name"],
        "efuse_hal_blk_version"
    );
    // the blocks the caller reads, a report (unit U14d)
    assert_eq!(
        f["peripherals"],
        serde_json::json!({ "reads": ["EFUSE0"], "writes": [] })
    );
    // `safe check` reports the blocks too, for each function of the set
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "get_act_hp_dbias",
        "--ann",
        &hp,
        "--function",
        "efuse_hal_blk_version",
        "--ann",
        &blk,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    for name in ["get_act_hp_dbias", "efuse_hal_blk_version"] {
        assert!(
            text.lines()
                .any(|l| l.starts_with(&format!("{name}: checked ("))
                    && l.ends_with(" µs; peripheral reads EFUSE0)")),
            "{name}: {text}"
        );
    }
    // the closed set proves the callee's contract on the same bytes
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "get_act_hp_dbias",
        "--ann",
        &hp,
        "--function",
        "efuse_hal_blk_version",
        "--ann",
        &blk,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    for name in ["get_act_hp_dbias", "efuse_hal_blk_version"] {
        assert!(
            text.lines()
                .any(|l| l.starts_with(&format!(
                    "{name}: proved (closed set of 2: get_act_hp_dbias, efuse_hal_blk_version; "
                )) && l.contains("; peripheral reads EFUSE0; theorem RV32Prove.set_get_act_hp_dbias.proved; axioms propext, Classical.choice, Quot.sound; ")),
            "{name}: {text}"
        );
    }
}

/// What an assumed callee is refused for, without Lean: bytes the screen does not accept (a store
/// into a block of ioDeny, a call, a global variable its signature does not name), no bytes in the
/// image (a ROM function), nothing in the set calling it, a name that is also a function of the set,
/// and a value that is not `SYM=FILE.ann`.
#[test]
fn safe_prove_refuses_an_assumed_callee_it_cannot_screen() {
    let elf = fixture_elf();
    let rt = fixture_ann("realtime_getres");
    let sum = fixture_ann("nc_sum");
    let callee = fixture_ann("esp_system_get_time_resolution");
    let dir = Scratch::new("assume-refused");
    let ann_for = |name: &str| {
        let f = dir.path(&format!("{name}.ann"));
        std::fs::write(
            &f,
            format!("#: fn {name} []\n#:   out a0: int\n#:   stack 0\n"),
        )
        .unwrap();
        format!("{name}={f}")
    };
    let run = |cmd: &str, extra: &[&str]| {
        let mut args = vec!["safe", cmd, &elf as &str];
        args.extend_from_slice(extra);
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        (out.status.code(), all)
    };
    for cmd in ["check", "prove"] {
        // stores into HP_APM, a block of ioDeny (unit U14d; CACHE's word before unit U21a opened
        // it): the model has no step for the store, so the contract could not hold; refused, and
        // the message says what the screen checks and that it is no proof
        let a = ann_for("apm_hal_enable_ctrl_filter_all");
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--assume",
                &a,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("apm_hal_enable_ctrl_filter_all: REJECTED [assume] the 4-byte store at 0x42008d70 (+0x8) writes 0x600990c4, in the peripheral window, but HP_APM [0x60099000, 0x6009a000) is a block no store may write (ioDeny)")
                && all.contains("What the screen checks:")
                && all.contains("not a proof"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains("proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
        // calls another function (`xPortInIsrContext`)
        let a = ann_for("_multi_heap_unlock");
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--assume",
                &a,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("_multi_heap_unlock: REJECTED [assume] the `jal` at 0x40805814 (+0x6)")
                && all.contains("it is a call"),
            "{cmd}: {all}"
        );
        // (unit U20c) a call to a stop ends the path: `check_lock_nonzero` passes the screen, and is
        // refused only because nothing of the set calls it
        let a = ann_for("check_lock_nonzero");
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--assume",
                &a,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains(
                "check_lock_nonzero: REJECTED [assume] the instruction scan found no call to it"
            ),
            "{cmd}: {all}"
        );
        // reads and writes `uxSchedulerSuspended` at a constant address, but its signature names no
        // global variable (unit U15d): the contract could not hold. Before U15d this was
        // `proved_assuming`, on a hypothesis no run meets
        let op_lock = fixture_ann("spi_flash_op_lock");
        let bare = dir.path("vTaskSuspendAll.ann");
        std::fs::write(&bare, "#: fn vTaskSuspendAll []\n#:   stack 0\n").unwrap();
        let a = format!("vTaskSuspendAll={bare}");
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "spi_flash_op_lock",
                "--ann",
                &op_lock,
                "--assume",
                &a,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("vTaskSuspendAll: REJECTED [assume] the 4-byte load at 0x4200c0a0 (+0x4) reads 0x40809000, but the byte at 0x40809000 is in no global variable of the signature"),
            "{cmd}: {all}"
        );
        assert!(!all.contains("proved"), "{cmd}: {all}");
        // a ROM function without the ROM image (`--rom`, unit U17a): no bytes in the image
        let a = ann_for("esp_rom_printf");
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--assume",
                &a,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains(
                "esp_rom_printf: REJECTED [assume] its bytes cannot be read from the image"
            ) && all.contains("give the ROM image, `--rom esp32c61_rev100_rom.elf`"),
            "{cmd}: {all}"
        );
        // a callee that passes the screen but that no function of the set calls
        let c = format!("esp_system_get_time_resolution={callee}");
        let (code, all) = run(
            cmd,
            &["--function", "nc_sum", "--ann", &sum, "--assume", &c],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains(
                "esp_system_get_time_resolution: REJECTED [assume] the instruction scan found no call to it"
            ),
            "{cmd}: {all}"
        );
        // proved and assumed at once
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--function",
                "esp_system_get_time_resolution",
                "--ann",
                &callee,
                "--assume",
                &c,
            ],
        );
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("REJECTED [assume]") && all.contains("proved or assumed, not both"),
            "{cmd}: {all}"
        );
        // not SYM=FILE.ann
        let (code, all) = run(
            cmd,
            &[
                "--function",
                "realtime_getres",
                "--ann",
                &rt,
                "--assume",
                "esp_system_get_time_resolution",
            ],
        );
        assert_eq!(code, Some(3), "{cmd}: {all}");
        assert!(all.contains("--assume takes SYM=FILE.ann"), "{cmd}: {all}");
    }
    // the refusal of the call itself points at both ways out
    let (code, all) = run("check", &["--function", "realtime_getres", "--ann", &rt]);
    assert_eq!(code, Some(1), "{all}");
    assert!(
        all.contains("or `--assume esp_system_get_time_resolution=FILE.ann` to assume its contract (the result is then `proved_assuming`)"),
        "{all}"
    );
}

/// A read-write range that the precondition puts over the function's own code (`p` within 8 bytes
/// of `0x4200b278`, `vListInitialise`'s address; not pinned to one address, which U15a refuses as an
/// annotation) can hold, and the checker accepts the stores into it, but then the
/// permission is not `Protected` on the code, the premise of the machine theorem: `safe prove`
/// finds no witness, says so and does not run Lean. Needs no Lean.
#[test]
fn safe_prove_riscv32_refuses_a_writable_range_over_the_code() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-over-code");
    let good = std::fs::read_to_string(fixture_ann("vListInitialise")).unwrap();
    let ann = dir.path("over.ann");
    std::fs::write(
        &ann,
        good.replacen("4 ∣ p", "4 ∣ p ∧ 1107341944 ≤ p ∧ p ≤ 1107341952", 1),
    )
    .unwrap();
    // `safe check` is the Rust checker alone and accepts it
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "vListInitialise",
        "--ann",
        &ann,
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let ledger = dir.path("over.ledger.json");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "vListInitialise",
        "--ann",
        &ann,
        "--ledger",
        &ledger,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains(
            "vListInitialise: REJECTED [sig] the precondition has no satisfying assignment found"
        ),
        "{all}"
    );
    assert!(
        all.contains("apart from each other and from the code"),
        "{all}"
    );
    assert!(
        !all.contains(": proved") && !all.contains("NOT PROVED"),
        "{all}"
    );
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    assert_eq!(led["files"][0]["functions"][0]["status"], "rejected");
}

/// A signature whose precondition no state satisfies would make `Meets` hold for any code. The
/// Rust checker accepts such an `.ann` (`safe check` says `checked`), but `safe prove` finds no
/// entry state, says so (`[sig]`), does not run Lean and does not say `proved`. Needs no Lean.
#[test]
fn safe_prove_riscv32_refuses_an_unsatisfiable_precondition() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-unsat");
    let good = std::fs::read_to_string(fixture_ann("nc_sum")).unwrap();
    let fixture = fixture_ann("nc_sum_contradiction");
    // the negative fixture is nc_sum.ann with `0 < 0` added to the entry constraint
    assert_eq!(
        std::fs::read_to_string(&fixture).unwrap(),
        good.replacen("where  4 ∣ p", "where  4 ∣ p ∧ 0 < 0", 1)
    );
    let mut cases = vec![("0 < 0 (the fixture)", fixture)];
    // other contradictions: with the borrowed range, and between conjuncts
    for (what, extra) in [
        (
            "the range leaves the address space",
            "4 * n + p > 4294967296",
        ),
        ("two values for n", "n = 3 ∧ n = 4"),
        ("p negative", "p < 0"),
    ] {
        let ann = dir.path(&format!("{}.ann", cases.len()));
        std::fs::write(&ann, good.replacen("4 ∣ p", &format!("4 ∣ p ∧ {extra}"), 1)).unwrap();
        cases.push((what, ann));
    }
    for (what, ann) in cases {
        let ledger = dir.path("unsat.ledger.json");
        let out = nc(&[
            "safe",
            "prove",
            &elf,
            "--function",
            "nc_sum",
            "--ann",
            &ann,
            "--ledger",
            &ledger,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{what}: {all}");
        assert!(
            all.contains(
                "nc_sum: REJECTED [sig] the precondition has no satisfying assignment found"
            ),
            "{what}: {all}"
        );
        assert!(all.contains("not proved"), "{what}: {all}");
        assert!(
            !all.contains(": proved") && !all.contains("NOT PROVED"),
            "{what}: {all}"
        );
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let f = &led["files"][0]["functions"][0];
        assert_eq!(f["status"], "rejected", "{what}: {f}");
        assert!(f.get("evidence").is_none(), "{what}: {f}");
    }
    // `safe check` is the Rust checker alone: it still says `checked`
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "nc_sum",
        "--ann",
        &fixture_ann("nc_sum_contradiction"),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert!(
        stdout(&out).starts_with("nc_sum: checked ("),
        "{}",
        stdout(&out)
    );
}

/// A peripheral register given as a borrowed range (unit U14a, docs/rv32/u14-periph-design.md,
/// "抜け道"): `efuse_hal_get_minor_chip_version` reads `0x600B484C` (EFUSE0), and an `.ann` that
/// borrows 80 bytes at `0x600B4800` read-only passes the Rust checker (`checked`), but `Sig.Pre`
/// keeps every capability off the peripheral window, so no entry state exists and `safe prove`
/// says `[sig]` without running Lean. Needs no Lean.
#[test]
fn safe_prove_riscv32_refuses_a_borrow_in_the_peripheral_window() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-io-borrow");
    let ann = dir.path("efuse_minor_borrow.ann");
    // a constant range (unit U15a: a parameter pinned to the address is refused as an annotation)
    std::fs::write(
        &ann,
        "#: fn efuse_hal_get_minor_chip_version []\n\
         #:   borrow 1611352064 ↦ bytes[80] ro\n\
         #:   out    a0: int\n\
         #:   stack  0\n",
    )
    .unwrap();
    let check = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "efuse_hal_get_minor_chip_version",
        "--ann",
        &ann,
    ]);
    assert_eq!(check.status.code(), Some(0), "{}", stdout(&check));
    assert!(
        stdout(&check).starts_with("efuse_hal_get_minor_chip_version: checked ("),
        "{}",
        stdout(&check)
    );
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "efuse_hal_get_minor_chip_version",
        "--ann",
        &ann,
    ]);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains(
            "efuse_hal_get_minor_chip_version: REJECTED [sig] the precondition has no satisfying assignment found"
        ),
        "{all}"
    );
    assert!(all.contains("peripheral window"), "{all}");
    assert!(
        !all.contains(": proved") && !all.contains("NOT PROVED"),
        "{all}"
    );
}

/// Nothing is proved that the checker rejects (a wrong `.ann`: status 1, the rejection, no
/// `proved`, no Lean), and the arguments `safe prove` does not take for riscv32 are errors.
#[test]
fn safe_prove_riscv32_does_not_prove_a_wrong_annotation_or_a_misuse() {
    let elf = fixture_elf();
    let dir = Scratch::new("prove-bad");
    let good = fixture_ann("nc_sum");
    let text = std::fs::read_to_string(&good).unwrap();
    for (what, from, to) in [
        ("buffer 4 bytes short", "bytes[4n]", "bytes[4n - 4]"),
        ("no alignment", "where  4 ∣ p", "where  2 ∣ p"),
    ] {
        assert!(text.contains(from), "{what}");
        let ann = dir.path("wrong.ann");
        std::fs::write(&ann, text.replacen(from, to, 1)).unwrap();
        let out = nc(&["safe", "prove", &elf, "--function", "nc_sum", "--ann", &ann]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{what}: {all}");
        assert!(
            all.contains("nc_sum: REJECTED nc_sum+0x12"),
            "{what}: {all}"
        );
        assert!(all.contains("not proved"), "{what}: {all}");
        assert!(
            !all.contains(": proved") && !all.contains(": checked"),
            "{what}: {all}"
        );
    }
    // an annotation that does not parse: invalid input, status 3
    let bad = dir.path("bad.ann");
    std::fs::write(&bad, text.replace("inv [i]", "inv [i")).unwrap();
    let out = nc(&["safe", "prove", &elf, "--function", "nc_sum", "--ann", &bad]);
    assert_eq!(out.status.code(), Some(3), "{}", stdout(&out));
    assert!(
        stderr(&out).contains("bad.ann:17: [annotation] "),
        "{}",
        stderr(&out)
    );
    assert!(!stdout(&out).contains("proved"));
    // misuse
    let sum_s = root().join("examples/typed/sum.s");
    let sum_s = sum_s.to_str().unwrap();
    let cases: Vec<(&str, Vec<&str>, i32, &str)> = vec![
        (
            "no --function and --ann",
            vec!["safe", "prove", &elf],
            3,
            "give --function SYM and --ann FILE.ann",
        ),
        (
            "no --ann",
            vec!["safe", "prove", &elf, "--function", "nc_sum"],
            3,
            "give --function SYM and --ann FILE.ann",
        ),
        (
            "another target",
            vec![
                "safe",
                "prove",
                &elf,
                "--function",
                "nc_sum",
                "--ann",
                &good,
                "--target",
                "aarch64",
            ],
            3,
            "expected aarch64, found riscv32",
        ),
        (
            "no such function",
            vec!["safe", "prove", &elf, "--function", "nope", "--ann", &good],
            3,
            "no symbol named nope",
        ),
        (
            "--ledger-from",
            vec![
                "safe",
                "prove",
                &elf,
                "--function",
                "nc_sum",
                "--ann",
                &good,
                "--ledger-from",
                "x.jsonl",
                "--ledger",
                "l.json",
            ],
            3,
            "--ledger-from",
        ),
        (
            "two files",
            vec![
                "safe",
                "prove",
                &elf,
                &elf,
                "--function",
                "nc_sum",
                "--ann",
                &good,
            ],
            2,
            "one riscv32 ELF32 image at a time",
        ),
        (
            "--function for another target",
            vec!["safe", "prove", sum_s, "--function", "sum"],
            2,
            "riscv32 ELF32 image",
        ),
    ];
    for (name, args, code, message) in cases {
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(code), "{name}: {args:?}\n{all}");
        assert!(all.contains(message), "{name}: {all}");
        assert!(!all.contains(": proved"), "{name}: {all}");
    }
}

/// U16: backward edges into a shared tail. `s_update_cache_state` jumps back to the tail that stores
/// and returns, and `charge_pump_enable` (with its callee) jumps back to its epilogue twice: both are
/// `checked`, the record lists the tail (`tails := [[17, 19]]`, parcels 0x22 and 0x26), and the first
/// is `proved`. Needs Lean for the proof.
#[test]
fn safe_prove_proves_backward_edges_into_a_tail() {
    const TEST: &str = "safe_prove_proves_backward_edges_into_a_tail";
    let elf = fixture_elf();
    let dir = Scratch::new("back-tail");
    let ann = fixture_ann("s_update_cache_state");
    let lean = dir.path("s_update_cache_state.lean");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "s_update_cache_state",
        "--ann",
        &ann,
        "--export-lean",
        &lean,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("s_update_cache_state: checked ("),
        "{text}"
    );
    let module = std::fs::read_to_string(&lean).unwrap();
    assert!(module.contains("tails := [[17, 19]]"), "{module}");
    let cpe = fixture_ann("charge_pump_enable");
    let blk = fixture_ann("efuse_hal_blk_version");
    let out = nc(&[
        "safe",
        "check",
        &elf,
        "--function",
        "charge_pump_enable",
        "--ann",
        &cpe,
        "--function",
        "efuse_hal_blk_version",
        "--ann",
        &blk,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(text.starts_with("charge_pump_enable: checked ("), "{text}");
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Main\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "s_update_cache_state",
        "--ann",
        &ann,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(text.starts_with("s_update_cache_state: proved ("), "{text}");
    assert!(
        text.contains("axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
}

fn rom_elf() -> String {
    root()
        .join("tests/rv32/fixtures/esp32c61_rev100_rom.elf")
        .to_str()
        .unwrap()
        .to_owned()
}

/// What `--rom` refuses, without Lean (unit U17a): a ROM image other than the pinned one (3), the
/// option on an image that is not riscv32 (2), and the ROM functions that reset the chip, named as
/// a function of the set or assumed (1).
#[test]
fn safe_check_and_prove_refuse_rom_misuse() {
    let elf = fixture_elf();
    let rom = rom_elf();
    let caller = fixture_ann("cache_hal_get_cache_line_size");
    let dir = Scratch::new("rom-misuse");
    let other = dir.path("other_rom.elf");
    let mut bytes = std::fs::read(&rom).unwrap();
    bytes.push(0);
    std::fs::write(&other, bytes).unwrap();
    let reset = dir.path("software_reset.ann");
    std::fs::write(&reset, "#: fn software_reset []\n#:   stack 0\n").unwrap();
    let assume = format!("software_reset={reset}");
    let heap_rw = dir.path("ets_get_bootloader_offset.ann");
    let heap_text = std::fs::read_to_string(fixture_ann("ets_get_bootloader_offset"))
        .unwrap()
        .replace(
            "global g_offset_of_active_bootloader ro",
            "global g_offset_of_active_bootloader rw",
        );
    std::fs::write(&heap_rw, heap_text).unwrap();
    for cmd in ["check", "prove"] {
        let run = |extra: &[&str]| {
            let mut args = vec!["safe", cmd, &elf as &str];
            args.extend_from_slice(extra);
            let out = nc(&args);
            (
                out.status.code(),
                format!("{}{}", stdout(&out), stderr(&out)),
            )
        };
        let (code, all) = run(&[
            "--rom",
            &other,
            "--function",
            "cache_hal_get_cache_line_size",
            "--ann",
            &caller,
        ]);
        assert_eq!(code, Some(3), "{cmd}: {all}");
        assert!(
            all.contains("[rom] sha256 ")
                && all.contains("is not that of esp32c61_rev100_rom.elf (c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e)"),
            "{cmd}: {all}"
        );
        let (code, all) = run(&[
            "--rom",
            &rom,
            "--function",
            "software_reset",
            "--ann",
            &reset,
        ]);
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("REJECTED [set] `software_reset` resets the chip"),
            "{cmd}: {all}"
        );
        let (code, all) = run(&[
            "--rom",
            &rom,
            "--function",
            "cache_hal_get_cache_line_size",
            "--ann",
            &caller,
            "--assume",
            &assume,
        ]);
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("`software_reset` resets the chip"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains("proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
        // without `--rom`: a call through the ROM's jump table (1) and a ROM function's name (3)
        let (code, all) = run(&[
            "--function",
            "cache_hal_get_cache_line_size",
            "--ann",
            &caller,
        ]);
        assert_eq!(code, Some(1), "{cmd}: {all}");
        assert!(
            all.contains("`--rom esp32c61_rev100_rom.elf`"),
            "{cmd}: {all}"
        );
        let imp = fixture_ann("Cache_Get_Line_Size");
        let (code, all) = run(&["--function", "Cache_Get_Line_Size", "--ann", &imp]);
        assert_eq!(code, Some(3), "{cmd}: {all}");
        assert!(
            all.contains("in the ROM: give the ROM image, `--rom esp32c61_rev100_rom.elf`"),
            "{cmd}: {all}"
        );
        // (unit U17b) `rw` on a ROM object that becomes heap after start-up (3)
        let (code, all) = run(&[
            "--rom",
            &rom,
            "--function",
            "ets_get_bootloader_offset",
            "--ann",
            &heap_rw,
        ]);
        assert_eq!(code, Some(3), "{cmd}: {all}");
        assert!(
            all.contains("[annotation] `global g_offset_of_active_bootloader rw`: g_offset_of_active_bootloader [0x4084e67c, 0x4084e680) is ROM data below 0x4084f5c8"),
            "{cmd}: {all}"
        );
        // `--rom` with an image that is not riscv32 (an RV64 typed assembly text)
        let text = root().join("examples/typed/sum.s");
        let out = nc(&["safe", cmd, "--rom", &rom, text.to_str().unwrap()]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(2), "{cmd}: {all}");
        assert!(all.contains("--rom"), "{cmd}: {all}");
    }
}

/// The callers of ROM functions of unit U17a, and (unit U17b) functions that name the ROM's
/// objects in `global` lines, proved with the ROM image (`--rom`): each closed set holds the
/// firmware functions, the ROM implementations named by `--function`, and the ROM jump-table
/// entries the callers go through, which `--rom` adds with their implementation's signature. Every line `proved` and names the ROM image and its sha256; the module's image has
/// segments of both ELF files and proves them disjoint and loadable. Then the ROM implementation
/// assumed instead (`proved_assuming`), in the same run as libgcc's 64-bit division in the ROM
/// (unit U17c), which the checker cannot check, assumed for `rtc_time_us_to_slowclk`. Needs Lean.
#[test]
fn safe_prove_proves_callers_of_rom_functions() {
    const TEST: &str = "safe_prove_proves_callers_of_rom_functions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-rom");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let rom = rom_elf();
    const ROM_NOTE: &str = "rom esp32c61_rev100_rom.elf sha256 c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e; ";
    let sets: [(&[&str], &[&str]); 4] = [
        (
            &["cache_hal_get_cache_line_size", "Cache_Get_Line_Size"],
            &["__call_Cache_Get_Line_Size"],
        ),
        (
            &["__shiftright128", "__lshrdi3", "__ashldi3"],
            &["__call___ashldi3", "__call___lshrdi3"],
        ),
        (
            &[
                "esp_reset_reason_init",
                "esp_reset_reason_get_hint",
                "rtc_get_reset_reason",
            ],
            &["__call_rtc_get_reset_reason"],
        ),
        // (unit U17b) the ROM's objects in `global` lines, of firmware and ROM functions
        (
            &[
                "esp_clk_cpu_freq",
                "esp_rom_get_bootloader_offset",
                "multi_heap_in_rom_init",
                "ets_update_cpu_frequency",
                "ets_get_cpu_frequency",
                "ets_get_bootloader_offset",
                "multi_heap_os_funcs_init",
            ],
            &[
                "__call_ets_get_cpu_frequency",
                "__call_ets_get_bootloader_offset",
                "__call_multi_heap_os_funcs_init",
            ],
        ),
    ];
    let logs = dir.path("logs");
    std::fs::create_dir_all(&logs).unwrap();
    for (k, (given, stubs)) in sets.iter().enumerate() {
        let anns: Vec<String> = given.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str, "--rom", &rom];
        for (n, a) in given.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let ledger = dir.path(&format!("rom{k}.ledger.json"));
        args.extend(["--ledger", &ledger, "--log-dir", &logs]);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        let all: Vec<&str> = given.iter().chain(stubs.iter()).copied().collect();
        assert_eq!(lines.len(), all.len(), "{text}");
        let n = all.len();
        for (name, line) in all.iter().zip(&lines) {
            assert!(
                line.starts_with(&format!(
                    "{name}: proved (closed set of {n}: {}",
                    all.join(", ")
                )),
                "{line}"
            );
            assert!(line.contains(ROM_NOTE), "{line}");
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
        let module =
            std::fs::read_to_string(Path::new(&logs).join(format!("rv32_set_{}.lean", given[0])))
                .unwrap();
        assert_eq!(module.matches("{ base := 0x").count(), n, "{n} segments");
        assert!(module.contains("{ base := 0x4000"), "a jump-table entry");
        assert!(module.contains("theorem disjoint : code.Disjoint = true := by decide +kernel"));
        assert!(module.contains("theorem loaded : ∃ m, code.Loaded m"));
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        for f in led["files"][0]["functions"].as_array().unwrap() {
            assert_eq!(f["status"], "proved", "{f}");
            assert_eq!(
                f["evidence"]["rom"]["name"], "esp32c61_rev100_rom.elf",
                "{f}"
            );
            assert_eq!(
                f["evidence"]["rom"]["sha256"],
                "c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e"
            );
            assert_eq!(f["evidence"]["set"], serde_json::json!(all), "{f}");
        }
    }
    // (unit U17b) the theorem states the ROM objects' ranges: s_ticks_per_us (0x4084fb8c) rw for
    // ets_update_cpu_frequency, g_offset_of_active_bootloader (0x4084e67c) ro
    let module =
        std::fs::read_to_string(Path::new(&logs).join("rv32_set_esp_clk_cpu_freq.lean")).unwrap();
    for range in [
        "base := (e (1082456972) []), len := (e (4) []), mode := .rw",
        "base := (e (1082451580) []), len := (e (4) []), mode := .ro",
    ] {
        assert!(module.contains(range), "{range}");
    }
    // the ROM implementation assumed: its bytes are the ROM image's, the entry is proved. In the
    // same run (unit U17c), libgcc's 64-bit division in the ROM, which the checker cannot check
    // (`__udivdi3.ann`), assumed for `rtc_time_us_to_slowclk`; their signatures name a ROM object
    let assumed: Vec<String> = ["Cache_Get_Line_Size", "__udivdi3", "__umoddi3"]
        .iter()
        .map(|n| format!("{n}={}", fixture_ann(n)))
        .collect();
    let callers = ["cache_hal_get_cache_line_size", "rtc_time_us_to_slowclk"];
    let caller_anns: Vec<String> = callers.iter().map(|n| fixture_ann(n)).collect();
    let mut args = vec!["safe", "prove", &elf as &str, "--rom", &rom];
    for (n, a) in callers.iter().zip(&caller_anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    for a in &assumed {
        args.extend(["--assume", a]);
    }
    let ledger = dir.path("assumed.ledger.json");
    args.extend(["--ledger", &ledger]);
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let lines: Vec<&str> = text.lines().collect();
    let all = [
        "cache_hal_get_cache_line_size",
        "rtc_time_us_to_slowclk",
        "__call_Cache_Get_Line_Size",
        "__call___udivdi3",
        "__call___umoddi3",
    ];
    assert_eq!(lines.len(), all.len(), "{text}");
    const CLZ: &str = "borrow 1073983808 ↦ bytes[256] ro out a0: int, a1: int stack 0";
    for (name, line) in all.iter().zip(&lines) {
        assert!(
            line.starts_with(&format!(
                "{name}: proved_assuming (assumes Cache_Get_Line_Size@0x4002ae14: fn Cache_Get_Line_Size [t] in a0: int(t) out a0: int(32) stack 0; __udivdi3@0x40031036: fn __udivdi3 [lo, hi, dlo, dhi] in a0: int(lo), a1: int(hi), a2: int(dlo), a3: int(dhi) {CLZ}; __umoddi3@0x40031394: fn __umoddi3 [lo, hi, dlo, dhi] in a0: int(lo), a1: int(hi), a2: int(dlo), a3: int(dhi) {CLZ}; proved set of 5: {}; ",
                all.join(", ")
            )),
            "{line}"
        );
        assert!(line.contains(ROM_NOTE), "{line}");
    }
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    for f in led["files"][0]["functions"].as_array().unwrap() {
        assert_eq!(f["status"], "proved_assuming", "{f}");
        let names: Vec<&str> = f["evidence"]["callees_assumed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["name"].as_str().unwrap())
            .collect();
        assert_eq!(
            names,
            ["Cache_Get_Line_Size", "__udivdi3", "__umoddi3"],
            "{f}"
        );
        assert_eq!(
            f["evidence"]["rom"]["sha256"],
            "c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e"
        );
    }
}

/// (Unit U22a) A call lends the callee a range of an argument borrow: the firmware's
/// `systimer_hal_init` passes its `hal` (4 bytes, `rw`) to the ROM's function of the same name, named
/// `rom:systimer_hal_init` (design question 7 (a)), through the ROM's jump-table entry. Without Lean:
/// `rom:` without `--rom` (3), and the ROM function assumed instead, which is refused (1: an assumed
/// callee is lent nothing, design question 5). With Lean: the closed set of three is `proved`.
#[test]
fn safe_prove_proves_a_call_that_lends_a_range() {
    const TEST: &str = "safe_prove_proves_a_call_that_lends_a_range";
    let elf = fixture_elf();
    let rom = rom_elf();
    let caller = fixture_ann("systimer_hal_init");
    let callee = fixture_ann("systimer_hal_init.rom");
    let run = |args: &[&str]| {
        let out = nc(args);
        (
            out.status.code(),
            format!("{}{}", stdout(&out), stderr(&out)),
        )
    };
    let (code, all) = run(&[
        "safe",
        "check",
        &elf,
        "--function",
        "rom:systimer_hal_init",
        "--ann",
        &callee,
    ]);
    assert_eq!(code, Some(3), "{all}");
    assert!(
        all.contains("`rom:systimer_hal_init` names the function `systimer_hal_init` of the ROM image: give the ROM image, `--rom esp32c61_rev100_rom.elf`"),
        "{all}"
    );
    let assume = format!("rom:systimer_hal_init={callee}");
    let (code, all) = run(&[
        "safe",
        "check",
        &elf,
        "--rom",
        &rom,
        "--function",
        "systimer_hal_init",
        "--ann",
        &caller,
        "--assume",
        &assume,
    ]);
    assert_eq!(code, Some(1), "{all}");
    assert!(
        all.contains("rom:systimer_hal_init: REJECTED [assume] it borrows a range that is not a global variable"),
        "{all}"
    );
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-lend");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--rom",
        &rom,
        "--function",
        "systimer_hal_init",
        "--ann",
        &caller,
        "--function",
        "rom:systimer_hal_init",
        "--ann",
        &callee,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let all = [
        "systimer_hal_init",
        "rom:systimer_hal_init",
        "__call_systimer_hal_init",
    ];
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), all.len(), "{text}");
    for (name, line) in all.iter().zip(&lines) {
        assert!(
            line.starts_with(&format!(
                "{name}: proved (closed set of 3: {}",
                all.join(", ")
            )),
            "{line}"
        );
        assert!(
            line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    assert!(lines[2].contains("calls rom:systimer_hal_init;"), "{text}");
}

/// (Unit U22b) A call lends word fields: the task watchdog's `esp_task_wdt_impl_timeout_triggered`
/// passes its 8 bytes `obj->hal`, read-only with the fields `{0: int(i), 4: int(0x60008000)}`, to
/// the ROM's watchdog HAL through the jump-table entries (the last by a tail call), and the callees'
/// `i`, which no register carries, is the caller's field. Without Lean: the caller without the fields
/// is refused (1: nothing gives the callee's `i`). With Lean: the closed set of seven is `proved`.
#[test]
fn safe_prove_proves_a_call_that_lends_fields() {
    const TEST: &str = "safe_prove_proves_a_call_that_lends_fields";
    let elf = fixture_elf();
    let rom = rom_elf();
    let caller = fixture_ann("esp_task_wdt_impl_timeout_triggered");
    let hal = [
        "wdt_hal_write_protect_disable",
        "wdt_hal_handle_intr",
        "wdt_hal_write_protect_enable",
    ];
    let set = |caller: &str| -> Vec<String> {
        let mut args: Vec<String> = vec![
            elf.clone(),
            "--rom".into(),
            rom.clone(),
            "--function".into(),
            "esp_task_wdt_impl_timeout_triggered".into(),
            "--ann".into(),
            caller.into(),
        ];
        for n in hal {
            args.extend([
                "--function".into(),
                n.into(),
                "--ann".into(),
                fixture_ann(n),
            ]);
        }
        args
    };
    let dir = Scratch::new("prove-lend-fields");
    let bare = dir.path("bare.ann");
    std::fs::write(
        &bare,
        std::fs::read_to_string(&caller)
            .unwrap()
            .replace("bytes[8] ro {0: int(i), 4: int(0x60008000)}", "bytes[8] ro"),
    )
    .unwrap();
    let mut args = vec!["safe".to_string(), "check".into()];
    args.extend(set(&bare));
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let out = nc(&args);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains("the callee's parameter `i` is not given by an `in` register as `int(i)`, nor by a field of this function"),
        "{all}"
    );
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let mut args = vec!["safe".to_string(), "prove".into()];
    args.extend(set(&caller));
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let all = [
        "esp_task_wdt_impl_timeout_triggered",
        "wdt_hal_write_protect_disable",
        "wdt_hal_handle_intr",
        "wdt_hal_write_protect_enable",
        "__call_wdt_hal_write_protect_disable",
        "__call_wdt_hal_write_protect_enable",
        "__call_wdt_hal_handle_intr",
    ];
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), all.len(), "{text}");
    for (name, line) in all.iter().zip(&lines) {
        assert!(
            line.starts_with(&format!("{name}: proved (closed set of 7: ")),
            "{line}"
        );
        assert!(
            line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    assert!(lines[2].contains("peripheral writes TIMG0;"), "{text}");
}

/// (Unit U22c) A call lends a range of the caller's stack: the panic handler's
/// `esp_panic_handler_disable_timg_wdts` stores two watchdog contexts in its frame, `{1, TIMG0}` and
/// `{2, TIMG1}`, and lends each, read-only, to the ROM's watchdog HAL through the jump-table entries;
/// the callees' `i` and `d` are the types of the slots. Without Lean: with wdt_hal_disable's
/// registers fixed at TIMG0, as wdt_hal_*.ann of unit U22b fix them, the second context is refused
/// (its slot is TIMG1's).
/// With Lean: the closed set of seven with the `.timg` signatures is `proved`.
#[test]
fn safe_prove_proves_a_call_that_lends_the_stack() {
    const TEST: &str = "safe_prove_proves_a_call_that_lends_the_stack";
    let elf = fixture_elf();
    let rom = rom_elf();
    let hal = [
        "wdt_hal_write_protect_disable",
        "wdt_hal_disable",
        "wdt_hal_write_protect_enable",
    ];
    let set = |suffix: &str| -> Vec<String> {
        let mut args: Vec<String> = vec![
            elf.clone(),
            "--rom".into(),
            rom.clone(),
            "--function".into(),
            "esp_panic_handler_disable_timg_wdts".into(),
            "--ann".into(),
            fixture_ann("esp_panic_handler_disable_timg_wdts"),
        ];
        for n in hal {
            args.extend([
                "--function".into(),
                n.into(),
                "--ann".into(),
                fixture_ann(&format!("{n}{suffix}")),
            ]);
        }
        args
    };
    let dir = Scratch::new("prove-lend-stack");
    let timg0 = dir.path("wdt_hal_disable.ann");
    std::fs::write(
        &timg0,
        std::fs::read_to_string(fixture_ann("wdt_hal_disable.timg"))
            .unwrap()
            .replace("[h, i, d]", "[h, i]")
            .replace("4: int(d)", "4: int(0x60008000)")
            .replace(" ∧ 0x60008000 ≤ d ∧ d ≤ 0x60009000 ∧ 4 ∣ d", ""),
    )
    .unwrap();
    let mut args = vec!["safe".to_string(), "check".into()];
    args.extend(set(".timg"));
    let disable = args
        .iter()
        .position(|a| a.ends_with("wdt_hal_disable.timg.ann"))
        .unwrap();
    args[disable] = timg0.clone();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let out = nc(&args);
    let all = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{all}");
    assert!(
        all.contains("but this function's slot at sp0 - 20 is 1610649600"),
        "{all}"
    );
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let mut args = vec!["safe".to_string(), "prove".into()];
    args.extend(set(".timg"));
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let all = [
        "esp_panic_handler_disable_timg_wdts",
        "wdt_hal_write_protect_disable",
        "wdt_hal_disable",
        "wdt_hal_write_protect_enable",
        "__call_wdt_hal_write_protect_disable",
        "__call_wdt_hal_write_protect_enable",
        "__call_wdt_hal_disable",
    ];
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), all.len(), "{text}");
    for (name, line) in all.iter().zip(&lines) {
        assert!(
            line.starts_with(&format!("{name}: proved (closed set of 7: ")),
            "{line}"
        );
        assert!(
            line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    assert!(
        lines[2].contains("peripheral writes TIMG0, TIMG1;"),
        "{text}"
    );
}

/// Firmware functions with CSR instructions (docs/rv32/u19-zicsr-design.md), proved in two Lean
/// runs, and one caller with its CSR-writing callees assumed. Unit U19b (reads):
/// `panic_prepare_frame_from_ctx` reads `mstatus`, `mtvec` and `mhartid`; `esp_log_early_timestamp`
/// reads `cycle` and calls the ROM's `ets_get_cpu_frequency`; `esp_log_timestamp` calls it (and
/// tail-calls it) with four firmware callees. Unit U19c (writes of `mintthresh`): FreeRTOS's
/// critical sections and their callers, and the ROM's `esprv_intc_int_set_threshold`.
#[test]
fn safe_prove_proves_functions_with_csr_instructions() {
    const TEST: &str = "safe_prove_proves_functions_with_csr_instructions";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-csr");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let rom = rom_elf();
    let sets: [(&[&str], &[&str]); 2] = [
        (
            &[
                "panic_prepare_frame_from_ctx",
                "esp_log_timestamp",
                "esp_log_early_timestamp",
                "ets_get_cpu_frequency",
                "xTaskGetSchedulerState",
                "xPortInIsrContext",
                "xTaskGetTickCountFromISR",
                "xTaskGetTickCount",
            ],
            &["__call_ets_get_cpu_frequency"],
        ),
        (
            &[
                "vPortEnterCritical",
                "xPortSetInterruptMaskFromISR",
                "vPortClearInterruptMaskFromISR",
                "__atomic_fetch_or_8",
                "_multi_heap_lock",
                "esp_cache_sync_ops_enter_critical_section",
                "periph_rcc_enter",
                "periph_rcc_acquire_enter",
                "periph_rcc_release_enter",
                "xPortInIsrContext",
                "esprv_intc_int_set_threshold",
            ],
            &[],
        ),
    ];
    for (k, (given, stubs)) in sets.iter().enumerate() {
        let anns: Vec<String> = given.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str, "--rom", &rom];
        for (n, a) in given.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let ledger = dir.path(&format!("csr{k}.ledger.json"));
        args.extend(["--ledger", &ledger]);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let all: Vec<&str> = given.iter().chain(stubs.iter()).copied().collect();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), all.len(), "{text}");
        for (name, line) in all.iter().zip(&lines) {
            assert!(
                line.starts_with(&format!(
                    "{name}: proved (closed set of {}: {}",
                    all.len(),
                    all.join(", ")
                )),
                "{line}"
            );
            assert!(
                line.contains("axioms propext, Classical.choice, Quot.sound; "),
                "{line}"
            );
        }
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        for f in led["files"][0]["functions"].as_array().unwrap() {
            assert_eq!(f["status"], "proved", "{f}");
        }
    }
    // (unit U19c) the --assume screen passes a callee that writes mintthresh
    let lock = fixture_ann("_multi_heap_lock");
    let enter = format!("vPortEnterCritical={}", fixture_ann("vPortEnterCritical"));
    let isr = format!("xPortInIsrContext={}", fixture_ann("xPortInIsrContext"));
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "_multi_heap_lock",
        "--ann",
        &lock,
        "--assume",
        &enter,
        "--assume",
        &isr,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with("_multi_heap_lock: proved_assuming (assumes vPortEnterCritical@0x408047a2: fn vPortEnterCritical [] borrow 1082167376 ↦ bytes[4] rw borrow 1082167372 ↦ bytes[4] rw stack 0; xPortInIsrContext@0x40804858: "),
        "{text}"
    );
}

/// U20b: functions that call `__assert_func` or `abort` on a path the facts allow
/// (docs/rv32/u20-noreturn-design.md). The call ends the path: the theorem is `MeetsStop` with the
/// stops, the line says `proved_may_stop` with their names and addresses, and the status is 0.
/// `vPortClearInterruptMaskFromISR`, the tail callee of `vPortExitCritical`, has no stop and stays
/// `proved`; `prvDeleteTCB.part.0` always stops and says so with `ensures false`. One Lean run for
/// the seven; without `ensures false` the last is refused before Lean. Needs Lean.
#[test]
fn safe_prove_proves_functions_that_may_stop() {
    const TEST: &str = "safe_prove_proves_functions_that_may_stop";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-stops");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    const ASSERT: &str = "stops __assert_func@0x40804036; ";
    let set: [(&str, Option<&str>); 7] = [
        ("rtc_clk_xtal_freq_get", Some(ASSERT)),
        ("mmu_hal_pages_to_bytes", Some("stops abort@0x40803fc0; ")),
        ("pcTaskGetName", Some(ASSERT)),
        ("xTaskGetIdleTaskHandleForCore", Some(ASSERT)),
        ("vPortExitCritical", Some(ASSERT)),
        ("vPortClearInterruptMaskFromISR", None),
        ("prvDeleteTCB.part.0", Some(ASSERT)),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    // `safe check` reports the stops too
    let mut args = vec!["safe", "check", &elf as &str];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.contains("rtc_clk_xtal_freq_get: checked (")
            && text.contains("µs; stops __assert_func@0x40804036; peripheral reads PCR)"),
        "{text}"
    );
    // `safe prove`, one Lean run
    args[1] = "prove";
    let ledger = dir.path("stops.ledger.json");
    let rows = dir.path("stops.jsonl");
    args.extend(["--ledger", &ledger, "--out", &rows]);
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), set.len(), "{text}");
    for ((n, stops), line) in set.iter().zip(&lines) {
        let head = match stops {
            Some(s) => format!("{n}: proved_may_stop ({s}closed set of 7: "),
            None => format!("{n}: proved (closed set of 7: "),
        };
        assert!(line.starts_with(&head), "{line}");
        assert!(
            line.contains("theorem RV32Prove.set_rtc_clk_xtal_freq_get.proved; axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    let rs: Vec<serde_json::Value> = std::fs::read_to_string(&rows)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    let fs = led["files"][0]["functions"].as_array().unwrap();
    assert_eq!((rs.len(), fs.len()), (set.len(), set.len()));
    for (((n, stops), r), f) in set.iter().zip(&rs).zip(fs) {
        assert_eq!(f["name"], *n);
        match stops {
            Some(s) => {
                let (name, addr) = s
                    .trim_start_matches("stops ")
                    .trim_end_matches("; ")
                    .split_once('@')
                    .unwrap();
                let want = serde_json::json!([{ "name": name, "address": addr }]);
                assert_eq!(r["result"], "proved_may_stop", "{r}");
                assert_eq!(r["stops"], want, "{r}");
                assert_eq!(f["status"], "proved_may_stop", "{f}");
                assert_eq!(f["stops"], want, "{f}");
            }
            None => {
                assert_eq!(r["result"], "proved", "{r}");
                assert!(r.get("stops").is_none(), "{r}");
                assert_eq!(f["status"], "proved", "{f}");
                assert!(f.get("stops").is_none(), "{f}");
            }
        }
    }
    // a function that always stops, without `ensures false`: refused before Lean
    let bare = dir.path("bare.ann");
    std::fs::write(
        &bare,
        std::fs::read_to_string(fixture_ann("prvDeleteTCB.part.0"))
            .unwrap()
            .replacen("#:   ensures false\n", "", 1),
    )
    .unwrap();
    for cmd in ["check", "prove"] {
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "prvDeleteTCB.part.0",
            "--ann",
            &bare,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{cmd}: {all}");
        assert!(
            all.contains("prvDeleteTCB.part.0: REJECTED [ret] every path of this function that the facts allow ends at a stop (`__assert_func` (0x40804036))"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains(": proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
    }
}

/// U20c: callees that may stop (docs/rv32/u20-noreturn-design.md). A caller's stops hold its
/// callees': `_multi_heap_unlock` calls `xPortInIsrContext` (no stop) and tail-calls
/// `vPortExitCritical` (which may call `__assert_func`), and `periph_rcc_exit` tail-calls it too, so
/// both are `proved_may_stop` with `__assert_func`; the callees without stops stay `proved`. One Lean
/// run for the closed set. Then `esp_clk_xtal_freq` with `rtc_clk_xtal_freq_get` assumed: the
/// screen ends the path at the call to `__assert_func`, the hypothesis is `MeetsStop` with it, and
/// the result is `proved_assuming` with the stops (a second Lean run). Needs Lean.
#[test]
fn safe_prove_composes_callees_that_may_stop() {
    const TEST: &str = "safe_prove_composes_callees_that_may_stop";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-stop-callees");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    const ASSERT: &str = "stops __assert_func@0x40804036; ";
    let set: [(&str, bool); 5] = [
        ("_multi_heap_unlock", true),
        ("periph_rcc_exit", true),
        ("xPortInIsrContext", false),
        ("vPortExitCritical", true),
        ("vPortClearInterruptMaskFromISR", false),
    ];
    let anns: Vec<String> = set.iter().map(|(n, _)| fixture_ann(n)).collect();
    let mut args = vec!["safe", "prove", &elf as &str];
    for ((n, _), a) in set.iter().zip(&anns) {
        args.extend(["--function", n, "--ann", a]);
    }
    let ledger = dir.path("callees.ledger.json");
    args.extend(["--ledger", &ledger]);
    let out = nc(&args);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    for (n, stops) in set {
        let head = if stops {
            format!("{n}: proved_may_stop ({ASSERT}closed set of 5: ")
        } else {
            format!("{n}: proved (closed set of 5: ")
        };
        assert!(
            text.lines().any(|l| l.starts_with(&head)
                && l.contains("theorem RV32Prove.set__multi_heap_unlock.proved; axioms propext, Classical.choice, Quot.sound; ")),
            "{head}\n{text}"
        );
    }
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    for f in led["files"][0]["functions"].as_array().unwrap() {
        let stops = set.iter().any(|(n, s)| f["name"] == *n && *s);
        assert_eq!(
            f["status"],
            if stops { "proved_may_stop" } else { "proved" },
            "{f}"
        );
    }
    // an assumed callee that may stop
    let rows = dir.path("assume.jsonl");
    let ledger = dir.path("assume.ledger.json");
    let assume = format!(
        "rtc_clk_xtal_freq_get={}",
        fixture_ann("rtc_clk_xtal_freq_get")
    );
    let xann = fixture_ann("esp_clk_xtal_freq");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "esp_clk_xtal_freq",
        "--ann",
        &xann,
        "--assume",
        &assume,
        "--out",
        &rows,
        "--ledger",
        &ledger,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    assert!(
        text.starts_with(&format!("esp_clk_xtal_freq: proved_assuming ({ASSERT}assumes rtc_clk_xtal_freq_get@0x40800d6a: fn rtc_clk_xtal_freq_get [] out a0: int(r) where r = 40 stack 16 (stops __assert_func@0x40804036)")),
        "{text}"
    );
    let r: serde_json::Value = serde_json::from_str(
        std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .next()
            .unwrap(),
    )
    .unwrap();
    let want = serde_json::json!([{ "name": "__assert_func", "address": "0x40804036" }]);
    assert_eq!(r["result"], "proved_assuming", "{r}");
    assert_eq!(r["stops"], want, "{r}");
    assert_eq!(r["assumes"][0]["stops"], want, "{r}");
    let led: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
    let f = &led["files"][0]["functions"][0];
    assert_eq!(f["status"], "proved_assuming", "{f}");
    assert_eq!(f["stops"], want, "{f}");
    assert_eq!(f["evidence"]["callees_assumed"][0]["stops"], want, "{f}");
    assert!(
        f["evidence"]["theorem"]
            .as_str()
            .unwrap()
            .contains("MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2"),
        "{f}"
    );
}

/// A member of a set in `safe_prove_proves_functions_that_may_loop`: its name, the line's head after
/// the name, and the (offset, address) of its row's loop if it has one.
type Member = (
    &'static str,
    &'static str,
    Option<(&'static str, &'static str)>,
);

/// U23b: functions that may not terminate (docs/rv32/u23-may-loop-design.md). A `partial` function's
/// loop heads need no `decreases`; its theorem is `MeetsP` (no termination), the line says
/// `proved_may_loop` with the heads of those loops, and the status is 0. `vPortYield` waits for its
/// own cross-core interrupt in the closed set of 7, whose other functions stay `proved` or
/// `proved_may_stop`; the two SPI waits and the two clock switches (with the ROM's
/// `ets_update_cpu_frequency`, `--rom`) are one closed set, and one of them is proved again with the
/// ROM callee assumed (`proved_assuming` with its loop). Without `partial` the loop head needs
/// `decreases`. Three Lean runs. Needs Lean.
#[test]
fn safe_prove_proves_functions_that_may_loop() {
    const TEST: &str = "safe_prove_proves_functions_that_may_loop";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-loops");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let rom = rom_elf();
    // (function, the line's head after the name, the loops of its row)
    let yield_set: [Member; 7] = [
        (
            "vPortYield",
            "proved_may_loop (loops vPortYield+0x26@0x4080482e; stops __assert_func@0x40804036; ",
            Some(("0x26", "0x4080482e")),
        ),
        ("vPortYieldFromISR", "proved (", None),
        ("esp_crosscore_int_send_yield", "proved_may_stop (", None),
        ("esp_crosscore_int_send", "proved_may_stop (", None),
        ("vPortEnterCritical", "proved (", None),
        ("vPortExitCritical", "proved_may_stop (", None),
        ("vPortClearInterruptMaskFromISR", "proved (", None),
    ];
    let wait_set: [Member; 6] = [
        (
            "spi_flash_hal_poll_cmd_done",
            "proved_may_loop (loops spi_flash_hal_poll_cmd_done+0x2@0x408024d4; closed set of 6: ",
            Some(("0x2", "0x408024d4")),
        ),
        (
            "spi_flash_hal_gpspi_poll_cmd_done",
            "proved_may_loop (loops spi_flash_hal_gpspi_poll_cmd_done+0x2@0x40801fa2; closed set of 6: ",
            Some(("0x2", "0x40801fa2")),
        ),
        (
            "rtc_clk_cpu_freq_to_xtal",
            "proved_may_loop (loops rtc_clk_cpu_freq_to_xtal+0x58@0x40800d56; stops abort@0x40803fc0; closed set of 6: ",
            Some(("0x58", "0x40800d56")),
        ),
        (
            "rtc_clk_cpu_freq_to_rc_fast",
            "proved_may_loop (loops rtc_clk_cpu_freq_to_rc_fast+0x4a@0x40803586; closed set of 6: ",
            Some(("0x4a", "0x40803586")),
        ),
        (
            "ets_update_cpu_frequency",
            "proved (closed set of 6: ",
            None,
        ),
        (
            "__call_ets_update_cpu_frequency",
            "proved (closed set of 6: ",
            None,
        ),
    ];
    let runs: [(&[Member], bool, &str); 2] = [
        (&yield_set, false, "vPortYield"),
        (&wait_set, true, "spi_flash_hal_poll_cmd_done"),
    ];
    for (set, with_rom, first) in runs {
        let given: Vec<&str> = set
            .iter()
            .map(|(n, _, _)| *n)
            .filter(|n| !n.starts_with("__call_"))
            .collect();
        let anns: Vec<String> = given.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str];
        if with_rom {
            args.extend(["--rom", &rom]);
        }
        for (n, a) in given.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let ledger = dir.path(&format!("{first}.ledger.json"));
        let rows = dir.path(&format!("{first}.jsonl"));
        args.extend(["--ledger", &ledger, "--out", &rows]);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), set.len(), "{text}");
        let rs: Vec<serde_json::Value> = std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let fs = led["files"][0]["functions"].as_array().unwrap();
        assert_eq!((rs.len(), fs.len()), (set.len(), set.len()));
        for ((((n, head, loops), line), r), f) in set.iter().zip(&lines).zip(&rs).zip(fs) {
            assert!(line.starts_with(&format!("{n}: {head}")), "{line}");
            assert!(
                line.contains(&format!(
                    "theorem RV32Prove.set_{first}.proved; axioms propext, Classical.choice, Quot.sound; "
                )),
                "{line}"
            );
            assert_eq!(f["name"], *n);
            let status = head.split(' ').next().unwrap();
            assert_eq!(r["result"], status, "{r}");
            assert_eq!(f["status"], status, "{f}");
            match loops {
                Some((off, addr)) => {
                    let want =
                        serde_json::json!([{ "function": n, "offset": off, "address": addr }]);
                    assert_eq!(r["loops"], want, "{r}");
                    assert_eq!(f["loops"], want, "{f}");
                }
                None => {
                    assert!(r.get("loops").is_none(), "{r}");
                    assert!(f.get("loops").is_none(), "{f}");
                }
            }
            // a `partial` function may stop too: its row lists the stops beside the loops
            assert_eq!(
                r.get("stops").is_some(),
                line.contains("; stops ") || line.contains("(stops ")
            );
        }
        assert!(
            led["meaning"].as_str().unwrap().contains(
                "proved_may_loop: the function's signature is `partial`, and its theorem is MeetsP"
            ),
            "{led}"
        );
    }
    // a `partial` function with its ROM callee assumed: `Prog.soundAP`, the word stays
    // `proved_assuming`, and the line and the row still list the loop
    let rc = fixture_ann("rtc_clk_cpu_freq_to_rc_fast");
    let assume = format!(
        "ets_update_cpu_frequency={}",
        fixture_ann("ets_update_cpu_frequency")
    );
    let rows = dir.path("assume.jsonl");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--rom",
        &rom,
        "--function",
        "rtc_clk_cpu_freq_to_rc_fast",
        "--ann",
        &rc,
        "--assume",
        &assume,
        "--out",
        &rows,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let line = text.lines().next().unwrap();
    assert!(
        line.starts_with("rtc_clk_cpu_freq_to_rc_fast: proved_assuming (loops rtc_clk_cpu_freq_to_rc_fast+0x4a@0x40803586; assumes ets_update_cpu_frequency@0x4001bf8c: ")
            && line.contains("axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
    let r: serde_json::Value = serde_json::from_str(
        std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .next()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(r["result"], "proved_assuming", "{r}");
    assert_eq!(
        r["loops"],
        serde_json::json!([{ "function": "rtc_clk_cpu_freq_to_rc_fast", "offset": "0x4a", "address": "0x40803586" }]),
        "{r}"
    );
    // without `partial`, the loop head needs `decreases`
    let bare = dir.path("bare.ann");
    std::fs::write(
        &bare,
        std::fs::read_to_string(fixture_ann("spi_flash_hal_poll_cmd_done"))
            .unwrap()
            .replacen("#: partial fn ", "#: fn ", 1),
    )
    .unwrap();
    for cmd in ["check", "prove"] {
        let out = nc(&[
            "safe",
            cmd,
            &elf,
            "--function",
            "spi_flash_hal_poll_cmd_done",
            "--ann",
            &bare,
        ]);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_ne!(out.status.code(), Some(0), "{cmd}: {all}");
        assert!(
            all.contains("a loop head needs `decreases EXPR`")
                && all.contains("or the function must be `partial`"),
            "{cmd}: {all}"
        );
        assert!(
            !all.contains(": proved") && !all.contains(": checked"),
            "{cmd}: {all}"
        );
    }
}

/// A member of a U23c closed set: the name, the line's head after the name, the (offset, address)
/// of its row's own loop if it has one, and its `partial_callees`.
type PartialMember = (
    &'static str,
    &'static str,
    Option<(&'static str, &'static str)>,
    &'static [&'static str],
);

/// U23c: `partial` callees (docs/rv32/u23-may-loop-design.md, "U23c の完了"). A `partial` function
/// may call or tail-call a `partial` callee: the ROM's `ets_delay_us` (it waits on `mcycle`) with its
/// four firmware callers, and `rtc_clk_cpu_freq_set_xtal`, whose callee
/// `rtc_clk_cpu_set_to_default_config` calls the `partial` `rtc_clk_cpu_freq_to_xtal`. Each caller is
/// `proved_may_loop` with `loops via CALLEE` in its line and `partial_callees` in its row and
/// ledger entry; the total functions of the set keep their word. `rtc_dig_clk8m_enable` is proved
/// again with `ets_delay_us` assumed (`MeetsP` in the hypothesis), and a set with a `partial` caller,
/// a total one and one that may stop is proved with a `partial` assumed callee. A total caller of a
/// `partial` callee is refused. Four Lean runs. Needs Lean.
#[test]
fn safe_prove_proves_callers_of_partial_callees() {
    const TEST: &str = "safe_prove_proves_callers_of_partial_callees";
    let Some(lake) = common::lake_or_skip(TEST) else {
        return;
    };
    let dir = Scratch::new("prove-partial-callees");
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            TEST,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return;
    }
    let elf = fixture_elf();
    let rom = rom_elf();
    const DELAY: &[&str] = &["__call_ets_delay_us"];
    let delay_set: [PartialMember; 6] = [
        (
            "rtc_dig_clk8m_enable",
            "proved_may_loop (loops via __call_ets_delay_us; closed set of 6: ",
            None,
            DELAY,
        ),
        (
            "rtc_dig_clk8m_disable",
            "proved_may_loop (loops via __call_ets_delay_us; closed set of 6: ",
            None,
            DELAY,
        ),
        (
            "rtc_clk_8m_enable",
            "proved_may_loop (loops via __call_ets_delay_us; closed set of 6: ",
            None,
            DELAY,
        ),
        (
            "rtc_clk_fast_src_set",
            "proved_may_loop (loops via __call_ets_delay_us; stops abort@0x40803fc0; closed set of 6: ",
            None,
            DELAY,
        ),
        (
            "ets_delay_us",
            "proved_may_loop (loops ets_delay_us+0x10@0x4001bf80; closed set of 6: ",
            Some(("0x10", "0x4001bf80")),
            &[],
        ),
        (
            "__call_ets_delay_us",
            "proved_may_loop (loops via ets_delay_us; closed set of 6: ",
            None,
            &["ets_delay_us"],
        ),
    ];
    let xtal_set: [PartialMember; 7] = [
        (
            "rtc_clk_cpu_freq_set_xtal",
            "proved_may_loop (loops via rtc_clk_cpu_set_to_default_config; stops abort@0x40803fc0, __assert_func@0x40804036; closed set of 7: ",
            None,
            &["rtc_clk_cpu_set_to_default_config"],
        ),
        (
            "rtc_clk_cpu_set_to_default_config",
            "proved_may_loop (loops via rtc_clk_cpu_freq_to_xtal; stops abort@0x40803fc0, __assert_func@0x40804036; closed set of 7: ",
            None,
            &["rtc_clk_cpu_freq_to_xtal"],
        ),
        (
            "rtc_clk_bbpll_disable",
            "proved (closed set of 7: ",
            None,
            &[],
        ),
        (
            "rtc_clk_xtal_freq_get",
            "proved_may_stop (stops __assert_func@0x40804036; closed set of 7: ",
            None,
            &[],
        ),
        (
            "rtc_clk_cpu_freq_to_xtal",
            "proved_may_loop (loops rtc_clk_cpu_freq_to_xtal+0x58@0x40800d56; stops abort@0x40803fc0; closed set of 7: ",
            Some(("0x58", "0x40800d56")),
            &[],
        ),
        (
            "ets_update_cpu_frequency",
            "proved (closed set of 7: ",
            None,
            &[],
        ),
        (
            "__call_ets_update_cpu_frequency",
            "proved (closed set of 7: ",
            None,
            &[],
        ),
    ];
    let runs: [(&[PartialMember], &str); 2] = [
        (&delay_set, "rtc_dig_clk8m_enable"),
        (&xtal_set, "rtc_clk_cpu_freq_set_xtal"),
    ];
    for (set, first) in runs {
        let given: Vec<&str> = set
            .iter()
            .map(|(n, _, _, _)| *n)
            .filter(|n| !n.starts_with("__call_"))
            .collect();
        let anns: Vec<String> = given.iter().map(|n| fixture_ann(n)).collect();
        let mut args = vec!["safe", "prove", &elf as &str, "--rom", &rom];
        for (n, a) in given.iter().zip(&anns) {
            args.extend(["--function", n, "--ann", a]);
        }
        let ledger = dir.path(&format!("{first}.ledger.json"));
        let rows = dir.path(&format!("{first}.jsonl"));
        args.extend(["--ledger", &ledger, "--out", &rows]);
        let out = nc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), set.len(), "{text}");
        let rs: Vec<serde_json::Value> = std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let led: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&ledger).unwrap()).unwrap();
        let fs = led["files"][0]["functions"].as_array().unwrap();
        assert_eq!((rs.len(), fs.len()), (set.len(), set.len()));
        for ((((n, head, loops, via), line), r), f) in set.iter().zip(&lines).zip(&rs).zip(fs) {
            assert!(line.starts_with(&format!("{n}: {head}")), "{line}");
            assert!(
                line.contains(&format!(
                    "theorem RV32Prove.set_{first}.proved; axioms propext, Classical.choice, Quot.sound; "
                )),
                "{line}"
            );
            assert_eq!(f["name"], *n);
            let status = head.split(' ').next().unwrap();
            assert_eq!(r["result"], status, "{r}");
            assert_eq!(f["status"], status, "{f}");
            if status == "proved_may_loop" {
                let want: serde_json::Value = match loops {
                    Some((off, addr)) => {
                        serde_json::json!([{ "function": n, "offset": off, "address": addr }])
                    }
                    None => serde_json::json!([]),
                };
                assert_eq!(r["loops"], want, "{r}");
                assert_eq!(f["loops"], want, "{f}");
            } else {
                assert!(r.get("loops").is_none(), "{r}");
            }
            if via.is_empty() {
                assert!(r.get("partial_callees").is_none(), "{r}");
                assert!(f.get("partial_callees").is_none(), "{f}");
            } else {
                assert_eq!(r["partial_callees"], serde_json::json!(via), "{r}");
                assert_eq!(f["partial_callees"], serde_json::json!(via), "{f}");
            }
        }
        assert!(
            led["meaning"]
                .as_str()
                .unwrap()
                .contains("partial_callees: the callees of a proved_may_loop function that are `partial` themselves"),
            "{led}"
        );
    }
    // `ets_delay_us` assumed: the hypothesis is its `MeetsP`, the word is `proved_assuming`, and the
    // line and the row still name the `partial` callee
    let dig = fixture_ann("rtc_dig_clk8m_enable");
    let assume = format!("ets_delay_us={}", fixture_ann("ets_delay_us"));
    let rows = dir.path("assume.jsonl");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--rom",
        &rom,
        "--function",
        "rtc_dig_clk8m_enable",
        "--ann",
        &dig,
        "--assume",
        &assume,
        "--out",
        &rows,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let line = text.lines().next().unwrap();
    assert!(
        line.starts_with("rtc_dig_clk8m_enable: proved_assuming (loops via __call_ets_delay_us; assumes ets_delay_us@0x4001bf70: partial fn ets_delay_us [u] ")
            && line.contains("axioms propext, Classical.choice, Quot.sound; "),
        "{text}"
    );
    let r: serde_json::Value = serde_json::from_str(
        std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .next()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(r["result"], "proved_assuming", "{r}");
    assert_eq!(r["loops"], serde_json::json!([]), "{r}");
    assert_eq!(
        r["partial_callees"],
        serde_json::json!(["__call_ets_delay_us"]),
        "{r}"
    );
    // a `partial` assumed callee in a set whose other members are total: `hA` says `MeetsP` for it,
    // and the three theorems `Prog.soundALP`, `soundALStop` and `soundAL` are each used once
    let partial_copy = |name: &str| {
        let path = dir.path(&format!("{name}.partial.ann"));
        std::fs::write(
            &path,
            std::fs::read_to_string(fixture_ann(name))
                .unwrap()
                .replacen(
                    &format!("#: fn {name} "),
                    &format!("#: partial fn {name} "),
                    1,
                ),
        )
        .unwrap();
        path
    };
    let send = partial_copy("esp_crosscore_int_send");
    let enter = format!("vPortEnterCritical={}", partial_copy("vPortEnterCritical"));
    let exit = fixture_ann("vPortExitCritical");
    let clear = fixture_ann("vPortClearInterruptMaskFromISR");
    let out = nc(&[
        "safe",
        "prove",
        &elf,
        "--function",
        "esp_crosscore_int_send",
        "--ann",
        &send,
        "--function",
        "vPortExitCritical",
        "--ann",
        &exit,
        "--function",
        "vPortClearInterruptMaskFromISR",
        "--ann",
        &clear,
        "--assume",
        &enter,
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}{}", stderr(&out));
    let heads = [
        "esp_crosscore_int_send: proved_assuming (loops via vPortEnterCritical; stops __assert_func@0x40804036; assumes vPortEnterCritical@0x408047a2: partial fn vPortEnterCritical [] ",
        "vPortExitCritical: proved_assuming (stops __assert_func@0x40804036; assumes vPortEnterCritical@0x408047a2: partial fn ",
        "vPortClearInterruptMaskFromISR: proved_assuming (assumes vPortEnterCritical@0x408047a2: partial fn ",
    ];
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), heads.len(), "{text}");
    for (line, head) in lines.iter().zip(heads) {
        assert!(
            line.starts_with(head)
                && line.contains("axioms propext, Classical.choice, Quot.sound; "),
            "{line}"
        );
    }
    // a total caller of the `partial` callee, in the set or assumed, is refused
    let total = dir.path("total.ann");
    std::fs::write(
        &total,
        std::fs::read_to_string(&dig)
            .unwrap()
            .replacen("#: partial fn ", "#: fn ", 1),
    )
    .unwrap();
    let delay = fixture_ann("ets_delay_us");
    let with_set: [&str; 4] = ["--function", "ets_delay_us", "--ann", &delay];
    let with_assume: [&str; 2] = ["--assume", &assume];
    for extra in [&with_set[..], &with_assume[..]] {
        let mut args = vec![
            "safe",
            "check",
            &elf as &str,
            "--rom",
            &rom,
            "--function",
            "rtc_dig_clk8m_enable",
            "--ann",
            &total,
        ];
        args.extend(extra);
        let out = nc(&args);
        let all = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{all}");
        assert!(
            all.contains(
                "rtc_dig_clk8m_enable: REJECTED rtc_dig_clk8m_enable+0x18 (0x40803b28): [call]"
            ) && all.contains("the callee `__call_ets_delay_us` is `partial`")
                && all.contains("so this function must be `partial` too"),
            "{all}"
        );
    }
}

struct ProofFixture {
    members: &'static [(&'static str, &'static str)],
    with_rom: bool,
    ann_suffix: &'static str,
}

impl ProofFixture {
    fn args(&self, action: &str) -> Vec<String> {
        let mut args = vec!["safe".into(), action.into(), fixture_elf()];
        if self.with_rom {
            args.extend(["--rom".into(), rom_elf()]);
        }
        for &(name, _) in self.members {
            if !name.starts_with("__call_") {
                args.extend([
                    "--function".into(),
                    name.into(),
                    "--ann".into(),
                    fixture_ann(&format!(
                        "{}{}",
                        name.trim_start_matches("rom:"),
                        self.ann_suffix
                    )),
                ]);
            }
        }
        args
    }

    fn label(&self) -> String {
        format!(
            "{}{}",
            self.members[0].0.trim_start_matches("rom:"),
            self.ann_suffix
        )
    }
}

#[test]
fn safe_prove_u107_constant_fields_and_index() {
    prove_fixtures(
        "safe_prove_u107_constant_fields_and_index",
        &[
            ProofFixture {
                members: &[
                    ("vQueueDelete", "proved"),
                    ("spi_flash_chip_generic_get_caps", "proved"),
                ],
                with_rom: false,
                ann_suffix: ".slice",
            },
            ProofFixture {
                members: &[("regdma_link_get_instance", "proved")],
                with_rom: false,
                ann_suffix: ".mode",
            },
        ],
        "4G",
    );
}

#[test]
fn safe_prove_u27_rom_frame() {
    prove_fixtures(
        "safe_prove_u27_rom_frame",
        &[ProofFixture {
            members: &[
                ("rom:usb_serial_device_print_is_enabled", "proved"),
                ("rom:ets_efuse_usb_print_is_disabled", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn safe_prove_u35_nested_rom_flush() {
    // The U53 interrupt routine is an independent root using the same fixed helpers.
    prove_fixtures(
        "safe_prove_u35_nested_rom_flush",
        &[ProofFixture {
            members: &[
                ("rom:uart_tx_flush", "proved_may_loop"),
                ("rom:usb_serial_device_tx_flush", "proved"),
                ("rom:uart_serial_tx_flush", "proved_may_loop"),
                ("rom:uart_hal_get_txfifo_count", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn safe_prove_u31_shared_rom_frames() {
    // Both pollers use the same two ROM segments. Their helper bytes occur
    // once in the image and their internal edges are checked independently.
    prove_fixtures(
        "safe_prove_u31_shared_rom_frames",
        &[ProofFixture {
            members: &[
                ("rom:uart_serial_tx_one_char", "proved_may_loop"),
                ("rom:uart_serial_tx_flush", "proved_may_loop"),
                ("rom:uart_hal_get_txfifo_count", "proved"),
                ("rom:uart_hal_write_fifo", "proved"),
                ("rom:ets_get_printf_channel", "proved"),
                ("rom:usb_serial_device_tx_flush", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn safe_prove_u33_uart_receive() {
    prove_fixtures(
        "safe_prove_u33_uart_receive",
        &[ProofFixture {
            members: &[
                ("rom:uart_serial_rx_one_char", "proved"),
                ("rom:uart_serial_rx_one_char_block", "proved_may_loop"),
                ("rom:uart_hal_get_rxfifo_count", "proved"),
                ("rom:uart_hal_read_fifo", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn safe_prove_u34_u35_rom_inputs_and_channel() {
    prove_fixtures(
        "safe_prove_u34_u35_rom_inputs_and_channel",
        &[ProofFixture {
            members: &[
                ("rom:uart_tx_switch", "proved"),
                ("rom:ets_set_printf_channel", "proved"),
                ("rom:usb_serial_device_rx_one_char", "proved"),
                ("rom:uart_hal_get_rxd_edge_cnt", "proved"),
                ("rom:uart_hal_get_autobaud_sts", "proved"),
                ("rom:uart_hal_get_low_pulse_cnt", "proved"),
                ("rom:uart_hal_get_high_pulse_cnt", "proved"),
                ("rom:uart_hal_get_intsts_mask", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn u31_uart_index_two_cannot_write_mspi0() {
    let dir = Scratch::new("uart-index");
    let path = dir.path("fifo.ann");
    std::fs::write(
        &path,
        "#: fn uart_hal_write_fifo [] in a0: int(2) stack 0\n",
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "check",
        &fixture_elf(),
        "--rom",
        &rom_elf(),
        "--function",
        "rom:uart_hal_write_fifo",
        "--ann",
        &path,
    ]);
    let text = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{text}");
    for want in ["uart_hal_write_fifo+0x8 ", "[store]", "MSPI0"] {
        assert!(text.contains(want), "{text}");
    }
}

#[test]
fn safe_prove_u28_rom_buffers() {
    prove_fixtures(
        "safe_prove_u28_rom_buffers",
        &[ProofFixture {
            members: &[
                ("rom:strnlen", "proved"),
                ("rom:memchr", "proved"),
                ("rom:strncmp", "proved"),
                ("rom:strncpy", "proved"),
                ("rom:memccpy", "proved"),
                ("rom:memrchr", "proved"),
            ],
            with_rom: true,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn safe_prove_u29_flash_queries() {
    prove_fixtures(
        "safe_prove_u29_flash_queries",
        &[ProofFixture {
            members: &[
                ("esp_mspi_get_alignment", "proved_may_loop"),
                ("is_partition_encrypted", "proved_may_loop"),
                ("esp_ptr_external_ram", "proved"),
                ("esp_efuse_is_flash_encryption_enabled", "proved_may_loop"),
                ("efuse_hal_flash_encryption_enabled", "proved_may_loop"),
                ("spi_flash_encryption_hal_check", "proved"),
                ("spi_flash_chip_winbond_get_caps", "proved"),
            ],
            with_rom: false,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn u28_u29_refuse_insufficient_borrows() {
    let dir = Scratch::new("bad-borrows");
    for (name, before, after, site, rule) in [
        (
            "rom:memccpy",
            "bytes[n] rw",
            "bytes[n] ro",
            "memccpy+0x16 ",
            "[store]",
        ),
        (
            "spi_flash_chip_winbond_get_caps",
            "p + 24 ↦",
            "p + 23 ↦",
            "spi_flash_chip_winbond_get_caps+0x0 ",
            "[load]",
        ),
    ] {
        let ann = std::fs::read_to_string(fixture_ann(name.trim_start_matches("rom:"))).unwrap();
        assert_eq!(ann.matches(before).count(), 1);
        let path = dir.path("bad.ann");
        std::fs::write(&path, ann.replace(before, after)).unwrap();
        let out = nc(&[
            "safe",
            "check",
            &fixture_elf(),
            "--rom",
            &rom_elf(),
            "--function",
            name,
            "--ann",
            &path,
        ]);
        let text = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(
            text.lines()
                .any(|line| line.contains(site) && line.contains(rule)),
            "{text}"
        );
    }
}

const U24_TIMG_MEMBERS: &[(&str, &str)] = &[
    ("esp_task_wdt_impl_timer_feed", "proved"),
    ("wdt_hal_write_protect_disable", "proved"),
    ("wdt_hal_feed", "proved"),
    ("wdt_hal_write_protect_enable", "proved"),
    ("__call_wdt_hal_write_protect_disable", "proved"),
    ("__call_wdt_hal_write_protect_enable", "proved"),
    ("__call_wdt_hal_feed", "proved"),
];

const U24_CI_FIXTURES: &[ProofFixture] = &[
    ProofFixture {
        members: &[("psa_free_key_slot", "proved")],
        with_rom: false,
        ann_suffix: "",
    },
    ProofFixture {
        members: &[("pmu_lp_system_init", "proved_may_stop")],
        with_rom: false,
        ann_suffix: "",
    },
    ProofFixture {
        members: &[
            ("pvt_func_enable", "proved_may_loop"),
            ("efuse_hal_blk_version", "proved"),
            ("ets_delay_us", "proved_may_loop"),
            ("__call_ets_delay_us", "proved_may_loop"),
        ],
        with_rom: true,
        ann_suffix: "",
    },
    // The two contracts encode the same timer bases as equalities or a page-aligned range.
    ProofFixture {
        members: U24_TIMG_MEMBERS,
        with_rom: true,
        ann_suffix: ".timg1-disj",
    },
    ProofFixture {
        members: U24_TIMG_MEMBERS,
        with_rom: true,
        ann_suffix: ".timg1-range",
    },
];

const U24_LARGE_FIXTURES: &[ProofFixture] = &[
    ProofFixture {
        members: &[("pmu_hp_system_init", "proved_may_stop")],
        with_rom: false,
        ann_suffix: "",
    },
    ProofFixture {
        members: &[
            ("pvt_auto_dbias_init", "proved_may_loop"),
            ("efuse_hal_blk_version", "proved"),
            ("ets_delay_us", "proved_may_loop"),
            ("__call_ets_delay_us", "proved_may_loop"),
        ],
        with_rom: true,
        ann_suffix: "",
    },
    ProofFixture {
        members: &[
            ("rtc_clk_cpu_freq_to_pll_160_mhz", "proved_may_loop"),
            ("pvt_func_enable", "proved_may_loop"),
            ("pvt_auto_dbias_init", "proved_may_loop"),
            ("charge_pump_init", "proved"),
            ("charge_pump_enable", "proved"),
            ("efuse_hal_blk_version", "proved"),
            ("ets_update_cpu_frequency", "proved"),
            ("ets_delay_us", "proved_may_loop"),
            ("__call_ets_update_cpu_frequency", "proved"),
            ("__call_ets_delay_us", "proved_may_loop"),
        ],
        with_rom: true,
        ann_suffix: "",
    },
];

#[test]
fn batch_does_not_claim_an_mmio_field_is_ram() {
    let out = nc(&[
        "safe",
        "batch",
        &fixture_elf(),
        "--infer",
        "--function",
        "pau_hal_set_regdma_entry_link_addr",
        "--prove",
    ]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1));
    let row = &doc["rows"][0];
    assert_eq!(row["result"], "needs_review", "{doc}");
    assert!(row.get("proof").is_none());
    assert_eq!(
        row["sources"]["pau_hal_set_regdma_entry_link_addr"]["origin"],
        "inferred"
    );
}

#[test]
fn batch_discovers_a_typed_target_and_replays_the_explicit_edge() {
    let scratch = Scratch::new("batch-target");
    if !proof_project_ready("batch-target", &scratch) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let name = "spi_flash_chip_generic_read_reg";
    let path = dir.path().join(format!("{name}.ann"));
    std::fs::write(
        &path,
        "#: fn spi_flash_chip_generic_read_reg [c,h,t,x]
#:   in a0: int(c), a2: int(x)
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(0x4200626f)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("nc_qmul.ann"),
        include_str!("../../../tests/rv32/fixtures/nc_qmul.ann"),
    )
    .unwrap();
    let elf = fixture_elf();
    let base = [
        "safe",
        "batch",
        &elf,
        "--ann-dir",
        dir.path().to_str().unwrap(),
        "--function",
        name,
    ];
    let mut args = base.to_vec();
    args.extend(["--prove", "--infer"]);
    let out = nc(&args);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let row = &doc["rows"][0];
    assert_eq!(row["result"], "proved");
    let ann = row["annotations"][name].as_str().unwrap();
    assert!(ann.contains("#: target 0x4200626e"));
    std::fs::write(path, ann).unwrap();
    assert!(nc(&base).status.success());
    let previous = dir.path().join("previous.json");
    std::fs::write(&previous, out.stdout).unwrap();
    args.extend(["--previous", previous.to_str().unwrap(), "--changed-only"]);
    let diff = nc(&args);
    assert!(diff.status.success());
    std::fs::write(&previous, &diff.stdout).unwrap();
    let diff = nc(&args);
    assert!(diff.status.success());
    let doc: serde_json::Value = serde_json::from_slice(&diff.stdout).unwrap();
    assert_eq!(doc["rows"][0]["result"], "skipped_unchanged");
    assert!(doc["rows"][0].get("proof").is_none());
}

#[path = "../../nocompiler-rv/tests/elfbuild/mod.rs"]
mod elfbuild;

#[test]
fn batch_u56_only_omits_an_unreachable_cycle() {
    use nocompiler_rv::elf::{EM_RISCV, ET_EXEC, STT_FUNC};
    let tmp = tempfile::tempdir().unwrap();
    let elf = tmp.path().join("cycle.elf");
    // f branches to ret when a0=0, otherwise tail-calls g. g calls itself.
    let words = [
        0x00050463u32,
        0x0080006f,
        0x00008067,
        0x000000ef,
        0x00008067,
    ];
    let start = 0x42000000;
    let data = words.into_iter().flat_map(u32::to_le_bytes).collect();
    std::fs::write(
        &elf,
        elfbuild::build(
            false,
            ET_EXEC,
            EM_RISCV,
            1,
            &[elfbuild::Sec {
                name: ".text",
                kind: elfbuild::PROGBITS,
                flags: elfbuild::AX,
                addr: start,
                data,
            }],
            &[
                elfbuild::Sym {
                    name: "f",
                    value: start,
                    size: 12,
                    kind: STT_FUNC,
                    shndx: 1,
                },
                elfbuild::Sym {
                    name: "g",
                    value: start + 12,
                    size: 8,
                    kind: STT_FUNC,
                    shndx: 1,
                },
            ],
        ),
    )
    .unwrap();
    for (value, want) in [(0, "checked"), (1, "blocked")] {
        std::fs::write(
            tmp.path().join("f.ann"),
            format!("#: fn f [] in a0: int({value}) stack 0\n"),
        )
        .unwrap();
        let out = nc(&[
            "safe",
            "batch",
            elf.to_str().unwrap(),
            "--function",
            "f",
            "--ann-dir",
            tmp.path().to_str().unwrap(),
        ]);
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(doc["rows"][0]["result"], want, "{doc}");
        assert_eq!(doc["rows"][0]["omitted_cyclic_dependencies"], value == 0);
    }
}

#[test]
fn batch_u60_reports_the_actual_cycle_and_rechecks_propagated_contracts() {
    let elf = fixture_elf();
    let out = nc(&[
        "safe",
        "batch",
        &elf,
        "--infer",
        "--function",
        "regdma_link_recursive_impl",
    ]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(doc["blockers"]["rules"]["cycle"], 1);
    assert!(
        doc["static_cycles"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(["regdma_link_recursive_impl"]))
    );
    assert!(doc["rows"][0].get("proof").is_none());

    let dir = Scratch::new("batch-u60");
    if !proof_project_ready("batch-u60", &dir) {
        return;
    }
    let out = nc(&[
        "safe",
        "batch",
        &elf,
        "--infer",
        "--prove",
        "--function",
        "esp_register_shutdown_handler",
        "--function",
        "_multi_heap_lock",
    ]);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["counts"], serde_json::json!({"proved":2}));
    let lock = doc["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["function"] == "_multi_heap_lock")
        .unwrap();
    assert_eq!(lock["sources"]["_multi_heap_lock"]["propagated"], true);
    assert!(
        lock["proof_annotations"]["_multi_heap_lock"]
            .as_str()
            .unwrap()
            .contains("global port_uxInterruptNesting ro")
    );
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("replay.json");
    std::fs::write(&path, serde_json::to_vec(&lock["annotations"]).unwrap()).unwrap();
    let replay = nc(&[
        "safe",
        "batch",
        &elf,
        "--infer",
        "--function",
        "_multi_heap_lock",
        "--repairs",
        path.to_str().unwrap(),
    ]);
    assert!(replay.status.success(), "{}", stdout(&replay));
    let doc: serde_json::Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(doc["rows"][0]["annotations"], lock["annotations"]);
}

#[test]
fn batch_proves_the_55_unannotated_leaves() {
    let dir = Scratch::new("batch-leaves");
    if !proof_project_ready("batch-leaves", &dir) {
        return;
    }
    let elf = fixture_elf();
    let mut args = vec!["safe", "batch", &elf, "--infer", "--prove"];
    let names = include_str!("../../../scripts/rv32/batch-leaves.txt");
    for name in names.lines() {
        args.extend(["--function", name]);
    }
    let out = nc(&args);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["counts"], serde_json::json!({"proved":55}));
    for row in report["rows"].as_array().unwrap() {
        let n = row["function"].as_str().unwrap();
        assert_eq!(row["annotations"][n], format!("#: fn {n} [] stack 0\n"));
    }
}

#[test]
fn batch_rechecks_repairs_without_changing_the_signature() {
    let dir = tempfile::tempdir().unwrap();
    let elf = fixture_elf();
    let good = include_str!("../../../tests/rv32/fixtures/nc_sum.ann");
    let header = good.split("[at ").next().unwrap();
    std::fs::write(dir.path().join("nc_sum.ann"), header).unwrap();
    let repair = dir.path().join("proposal.json");
    let check = |text: &str| {
        std::fs::write(&repair, serde_json::json!({"nc_sum":text}).to_string()).unwrap();
        let out = nc(&[
            "safe",
            "batch",
            &elf,
            "--ann-dir",
            dir.path().to_str().unwrap(),
            "--function",
            "nc_sum",
            "--repairs",
            repair.to_str().unwrap(),
        ]);
        let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        (out.status.code(), json)
    };
    let (code, report) = check(good);
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(report["counts"]["checked"], 1);
    let (code, report) = check(&good.replace("fn nc_sum", "partial fn nc_sum"));
    assert_eq!(code, Some(1));
    assert!(
        report["rows"][0]["reason"]
            .as_str()
            .unwrap()
            .contains("preserve")
    );
}

#[test]
fn batch_proves_closures_and_splits_off_empty_contracts() {
    let dir = Scratch::new("batch");
    if !proof_project_ready("batch", &dir) {
        return;
    }
    let elf = fixture_elf();
    let anns = tempfile::tempdir().unwrap();
    for n in ["realtime_getres", "esp_system_get_time_resolution"] {
        std::fs::copy(
            root().join(format!("tests/rv32/fixtures/{n}.ann")),
            anns.path().join(format!("{n}.ann")),
        )
        .unwrap();
    }
    std::fs::write(
        anns.path().join("nc_qmul.ann"),
        "#: fn nc_qmul [x] in a0: int(x) where x < x stack 0\n",
    )
    .unwrap();
    let out = nc(&[
        "safe",
        "batch",
        &elf,
        "--ann-dir",
        anns.path().to_str().unwrap(),
        "--infer",
        "--prove",
        "--jobs",
        "2",
        "--function",
        "realtime_getres",
        "--function",
        "esp_system_get_time_resolution",
        "--function",
        "nc_qmul",
        "--function",
        "esp_mspi_pin_init",
    ]);
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1), "{report}");
    assert_eq!(report["counts"]["proved"], 3, "{report}");
    assert_eq!(report["counts"]["not_proved"], 1, "{report}");
    let rows = report["rows"].as_array().unwrap();
    let caller = rows
        .iter()
        .find(|r| r["function"] == "realtime_getres")
        .unwrap();
    assert!(caller["annotations"]["esp_system_get_time_resolution"].is_string());
    assert_eq!(
        caller["proof"]["axioms"],
        serde_json::json!(["propext", "Classical.choice", "Quot.sound"])
    );
}

fn proof_project_ready(test: &str, dir: &Scratch) -> bool {
    let Some(lake) = common::lake_or_skip(test) else {
        return false;
    };
    let probe = dir.path("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let built = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&probe)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    if !built.status.success() {
        common::rv32_missing(
            test,
            "the built Lean project (cd lean && lake build NoCompiler)",
        );
        return false;
    }
    true
}

fn prove_fixtures(test: &str, fixtures: &[ProofFixture], mem: &str) {
    let dir = Scratch::new(test);
    if !proof_project_ready(test, &dir) {
        return;
    }
    let axioms = serde_json::json!(["propext", "Classical.choice", "Quot.sound"]);
    let timer_writes = serde_json::json!(["TIMG0", "TIMG1"]);
    for fixture in fixtures {
        let label = fixture.label();
        let rows = dir.path(&format!("{label}.jsonl"));
        let args = fixture.args("prove");
        let mut args: Vec<&str> = args.iter().map(String::as_str).collect();
        args.extend(["--mem", mem, "--timeout", "180", "--out", &rows]);
        let out = nc(&args);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{label}: {}{}",
            stdout(&out),
            stderr(&out)
        );
        let rows: Vec<serde_json::Value> = std::fs::read_to_string(&rows)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows.len(), fixture.members.len(), "{label}: {rows:?}");
        for &(name, status) in fixture.members {
            let row = rows
                .iter()
                .find(|row| row["function"] == name)
                .unwrap_or_else(|| panic!("{label}: missing proof row for {name}: {rows:?}"));
            assert_eq!(row["target"], "riscv32", "{label}: {row}");
            assert_eq!(row["result"], status, "{label}: {row}");
            assert_eq!(row["axioms"], axioms, "{label}: {row}");
            match name {
                "rom:ets_set_printf_channel" => assert_eq!(
                    row["globals"]["writes"],
                    serde_json::json!(["ets_printf_uart"])
                ),
                "rom:usb_serial_device_rx_one_char" => assert_eq!(
                    row["peripherals"]["reads"],
                    serde_json::json!(["USB_SERIAL_JTAG"])
                ),
                "rom:uart_serial_rx_one_char_block" => assert_eq!(
                    row["loops"],
                    serde_json::json!([{
                        "function": name, "offset": "0x6", "address": "0x4002539a"
                    }])
                ),
                "rom:uart_hal_get_rxfifo_count" | "rom:uart_hal_read_fifo" => assert_eq!(
                    row["peripherals"]["reads"],
                    serde_json::json!(["UART0", "UART1", "MSPI0", "UART2"])
                ),
                "rom:uart_tx_flush" => {
                    assert_eq!(row["loops"], serde_json::json!([]));
                    assert_eq!(
                        row["partial_callees"],
                        serde_json::json!(["rom:uart_serial_tx_flush"])
                    );
                }
                "rom:uart_serial_tx_one_char" | "rom:uart_serial_tx_flush" => {
                    let (offset, address) = if name.ends_with("flush") {
                        ("0x6", "0x4002536e")
                    } else {
                        ("0xc", "0x4002534c")
                    };
                    assert_eq!(
                        row["loops"],
                        serde_json::json!([{
                            "function": name, "offset": offset, "address": address
                        }])
                    );
                }
                "rom:uart_hal_write_fifo" => assert_eq!(
                    row["peripherals"]["writes"],
                    serde_json::json!(["UART0", "UART1", "UART2"])
                ),
                "rom:usb_serial_device_tx_flush" => assert_eq!(
                    row["peripherals"]["writes"],
                    serde_json::json!(["USB_SERIAL_JTAG"])
                ),
                _ => {}
            }
            if matches!(
                name,
                "pmu_lp_system_init" | "pmu_hp_system_init" | "rtc_clk_cpu_freq_to_pll_160_mhz"
            ) {
                let stops = serde_json::json!([
                    {"name": "abort", "address": "0x40803fc0"},
                    {"name": "__assert_func", "address": "0x40804036"}
                ]);
                assert_eq!(row["stops"], stops, "{label}: {row}");
            } else {
                assert!(row.get("stops").is_none(), "{label}: {row}");
            }
            if name.starts_with("wdt_hal_") {
                assert_eq!(row["peripherals"]["writes"], timer_writes, "{label}: {row}");
            }
        }
    }
}

#[test]
fn safe_check_checks_u24_firmware_fixtures() {
    for fixture in U24_CI_FIXTURES.iter().chain(U24_LARGE_FIXTURES) {
        let args = fixture.args("check");
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let out = nc(&args);
        let text = stdout(&out);
        let label = fixture.label();
        assert_eq!(
            out.status.code(),
            Some(0),
            "{label}: {text}{}",
            stderr(&out)
        );
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), fixture.members.len(), "{label}: {text}");
        for &(name, _) in fixture.members {
            let prefix = format!("{name}: checked (");
            assert!(
                lines.iter().any(|line| line.starts_with(&prefix)),
                "{label}: {text}"
            );
        }
    }
}

#[test]
fn safe_prove_proves_u24_firmware_fixtures() {
    prove_fixtures(
        "safe_prove_proves_u24_firmware_fixtures",
        U24_CI_FIXTURES,
        "4G",
    );
}

#[test]
#[ignore = "large U24 Lean proofs use up to 16 GiB outside the 4 GiB CI budget"]
fn safe_prove_proves_large_u24_firmware_fixtures() {
    prove_fixtures(
        "safe_prove_proves_large_u24_firmware_fixtures",
        U24_LARGE_FIXTURES,
        "16G",
    );
}

// U25b: the outermost caller supplies both callback addresses in its own
// instructions. Only one word of readable memory is required at entry.
#[test]
fn safe_prove_follows_callbacks_from_c() {
    let test = "safe_prove_follows_callbacks_from_c";
    let dir = Scratch::new(test);
    let Some(lld) = common::tool("LD_LLD", &["ld.lld", "ld.lld-20", "ld.lld-19", "ld.lld-18"])
    else {
        common::rv32_missing(test, "ld.lld (set LD_LLD)");
        return;
    };
    if !proof_project_ready(test, &dir) {
        return;
    }
    let src = root().join("examples/rv32/callbacks");
    let obj = dir.path("callbacks.o");
    let elf = dir.path("callbacks.elf");
    let rows = dir.path("callbacks.jsonl");
    let build = Command::new(clang())
        .args([
            "--target=riscv32-unknown-elf",
            "-march=rv32imc",
            "-mabi=ilp32",
            "-O2",
            "-ffreestanding",
            "-c",
        ])
        .arg(src.join("callbacks.c"))
        .args(["-o", &obj])
        .output()
        .unwrap();
    assert!(build.status.success(), "clang: {}", stderr(&build));
    let link = |reader: &str| {
        let out = Command::new(&lld)
            .args([
                "-m",
                "elf32lriscv",
                "--entry=run",
                &format!("--section-start=.reader={reader}"),
                "--section-start=.transform=0x42000040",
                "-Ttext=0x42000080",
                &obj,
                "-o",
                &elf,
            ])
            .output()
            .unwrap();
        assert!(out.status.success(), "ld.lld: {}", stderr(&out));
    };
    let names = ["run", "dispatch", "increment", "read_word"];
    let anns = names.map(|n| src.join(format!("{n}.ann")).to_str().unwrap().to_owned());
    let mut args = vec!["safe", "prove", &elf];
    for (name, ann) in names.iter().zip(&anns) {
        args.extend(["--function", name, "--ann", ann]);
    }
    link("0x42000000");
    let mut prove = args.clone();
    prove.extend(["--mem", "4G", "--timeout", "180", "--out", &rows]);
    let out = nc(&prove);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    let text = std::fs::read_to_string(rows).unwrap();
    let results: Vec<serde_json::Value> = text
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(results.len(), names.len(), "{text}");
    for (i, name) in names.iter().enumerate() {
        let row = results.iter().find(|r| r["function"] == *name).unwrap();
        assert_eq!(row["result"], "proved", "{row}");
        assert_eq!(row["set"], serde_json::json!(names), "{row}");
        assert_eq!(
            row["callees"],
            serde_json::json!(names.get(i + 1).as_slice()),
            "{row}"
        );
        assert_eq!(
            row["axioms"],
            serde_json::json!(["propext", "Classical.choice", "Quot.sound"]),
            "{row}"
        );
    }

    // A correct target still has to satisfy the callee's borrow.
    args[1] = "check";
    let short = dir.path("short.ann");
    let dispatch = std::fs::read_to_string(&anns[1]).unwrap();
    std::fs::write(&short, dispatch.replace("bytes[4]", "bytes[3]")).unwrap();
    let mut limited = args.clone();
    *limited.iter_mut().find(|a| **a == anns[1]).unwrap() = &short;
    let out = nc(&limited);
    let msg = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{msg}");
    assert!(
        msg.contains("dispatch+0x0")
            && msg.contains("[call]")
            && msg.contains("callee `increment` is lent bytes"),
        "{msg}"
    );

    // Relink the same object without updating the address in the contract.
    link("0x42000004");
    let out = nc(&args);
    let msg = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{msg}");
    assert!(
        msg.contains("increment+0x4")
            && msg.contains("[call]")
            && msg.contains("0x42000004")
            && msg.contains("0x42000000"),
        "{msg}"
    );
}

// The tail case also checks that jalr clears the low bit of the loaded word.
// U25 controls use real ELF instructions with deliberately chosen callback
// contracts. These are not evidence of the callbacks installed at runtime.
#[test]
fn safe_prove_checks_single_indirect_targets() {
    let dir = Scratch::new("u25-single-target");
    if !proof_project_ready("safe_prove_checks_single_indirect_targets", &dir) {
        return;
    }
    let elf = fixture_elf();
    for (caller, callee, ann, addr) in [
        (
            "spiflash_end_default",
            "esp_system_get_time_resolution",
            "#: fn spiflash_end_default [c,h,x]
#:   in a0: int(c), a1: int(x)
#:   borrow c ↦ bytes[16] ro {8: int(h)}
#:   borrow h ↦ bytes[8] ro {4: int(0x408002c4)}
#:   where 4 ∣ c ∧ 4 ∣ h
#:   stack 32
[at .Lspiflash_end_default_4]
#: join a1: int
[at .Lspiflash_end_default_14]
#: target esp_system_get_time_resolution
[at .Lspiflash_end_default_1c]
#: join",
            "0x408002c4",
        ),
        (
            "spi_flash_chip_generic_read_reg",
            "nc_qmul",
            "#: fn spi_flash_chip_generic_read_reg [c,h,t,x]
#:   in a0: int(c), a2: int(x)
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(0x4200626f)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64
[at .Lspi_flash_chip_generic_read_reg_8]
#: target 0x4200626e",
            "0x4200626f",
        ),
    ] {
        let source = dir.path(&format!("{caller}.ann"));
        let rows = dir.path(&format!("{caller}.jsonl"));
        let callee_ann = fixture_ann(callee);
        // Put the caller first so that its dependency must be discovered.
        let args = [
            &elf[..],
            "--function",
            caller,
            "--ann",
            &source,
            "--function",
            callee,
            "--ann",
            &callee_ann,
        ];
        std::fs::write(&source, ann).unwrap();
        let mut prove = vec!["safe", "prove"];
        prove.extend(args);
        prove.extend(["--mem", "4G", "--timeout", "180", "--out", &rows]);
        let out = nc(&prove);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{caller}: {}{}",
            stdout(&out),
            stderr(&out)
        );
        let text = std::fs::read_to_string(&rows).unwrap();
        let results: Vec<serde_json::Value> = text
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert_eq!(results.len(), 2, "{text}");
        for name in [caller, callee] {
            let row = results.iter().find(|r| r["function"] == name).unwrap();
            assert_eq!(row["result"], "proved", "{text}");
            assert_eq!(
                row["axioms"],
                serde_json::json!(["propext", "Classical.choice", "Quot.sound"]),
                "{text}"
            );
        }

        // Keep the directive and both members, changing only the loaded word.
        std::fs::write(&source, ann.replace(addr, "0x42000000")).unwrap();
        let mut check = vec!["safe", "check"];
        check.extend(args);
        let out = nc(&check);
        let msg = format!("{}{}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{msg}");
        assert!(msg.contains(caller) && msg.contains("0x42000000"), "{msg}");
    }
}

#[test]
fn batch_u57_closed_partial_tail_cycle() {
    use nocompiler_rv::elf::{EM_RISCV, ET_EXEC, STT_FUNC};
    let tmp = tempfile::tempdir().unwrap();
    let elf = tmp.path().join("cycle.elf");
    // f branches to ret when a0=0, otherwise tail-calls g. g branches to ret or jumps back to f.
    let words = [
        0x00050463u32,
        0x0080006f,
        0x00008067,
        0x00050463,
        0xff1ff06f,
        0x00008067,
    ];
    let start = 0x42000000;
    let data = words.into_iter().flat_map(u32::to_le_bytes).collect();
    std::fs::write(
        &elf,
        elfbuild::build(
            false,
            ET_EXEC,
            EM_RISCV,
            1,
            &[elfbuild::Sec {
                name: ".text",
                kind: elfbuild::PROGBITS,
                flags: elfbuild::AX,
                addr: start,
                data,
            }],
            &[
                elfbuild::Sym {
                    name: "f",
                    value: start,
                    size: 12,
                    kind: STT_FUNC,
                    shndx: 1,
                },
                elfbuild::Sym {
                    name: "g",
                    value: start + 12,
                    size: 12,
                    kind: STT_FUNC,
                    shndx: 1,
                },
            ],
        ),
    )
    .unwrap();

    let dir = Scratch::new("u57");
    if !proof_project_ready("u57", &dir) {
        return;
    }
    std::fs::write(tmp.path().join("f.ann"), "#: partial fn f [] stack 0\n").unwrap();
    for (header, want) in [
        ("fn g [] stack 0", "blocked"),
        ("partial fn g [] stack 16", "blocked"),
        ("partial fn g [] stack 0", "proved_may_loop"),
    ] {
        std::fs::write(tmp.path().join("g.ann"), format!("#: {header}\n")).unwrap();
        let out = nc(&[
            "safe",
            "batch",
            elf.to_str().unwrap(),
            "--function",
            "f",
            "--function",
            "g",
            "--ann-dir",
            tmp.path().to_str().unwrap(),
            "--prove",
        ]);
        let doc: serde_json::Value =
            serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{}", stderr(&out)));
        assert_eq!(doc["rows"].as_array().unwrap().len(), 2);
        for row in doc["rows"].as_array().unwrap() {
            assert_eq!(row["result"], want, "{doc}");
            if want == "proved_may_loop" {
                assert_eq!(
                    row["proof"]["loops"],
                    serde_json::json!([{"function":"f","offset":"0x0","address":"0x42000000"}])
                );
            }
            assert_eq!(row["omitted_cyclic_dependencies"], false);
        }
    }
}

#[test]
fn safe_prove_u55_short_rom_memset() {
    prove_fixtures(
        "safe_prove_u55_short_rom_memset",
        &[
            ProofFixture {
                members: &[("rom:memset", "proved")],
                with_rom: true,
                ann_suffix: ".short.rom",
            },
            ProofFixture {
                members: &[("rom:esprv_intc_int_enable", "proved")],
                with_rom: true,
                ann_suffix: ".zero.rom",
            },
        ],
        "4G",
    );
}

#[test]
fn u64_batch_infers_terminal_stops() {
    let dir = Scratch::new("u64-stops");
    if !proof_project_ready("u64-stops", &dir) {
        return;
    }
    let elf = fixture_elf();
    let names = [
        "spi_timing_get_flash_timing_param",
        "prvDeleteTCB.part.0",
        "intr_get_item.part.0",
        "memspi_host_erase_block.part.0",
        "regdma_find_module_link_head.part.0",
    ];
    let mut args = vec!["safe", "batch", &elf, "--infer", "--prove", "--mem", "4G"];
    for name in names {
        args.extend(["--function", name]);
    }
    let out = nc(&args);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let rows = doc["rows"].as_array().unwrap();
    assert_eq!(rows.len(), names.len());
    for name in names {
        let row = rows.iter().find(|row| row["function"] == name).unwrap();
        let (stop, address) = if name == names[0] {
            ("abort", "0x40803fc0")
        } else {
            ("__assert_func", "0x40804036")
        };
        assert_eq!(row["result"], "proved_may_stop", "{row}");
        assert_eq!(
            row["proof"]["stops"],
            serde_json::json!([{"name":stop,"address":address}])
        );
        assert!(
            row["annotations"][name]
                .as_str()
                .unwrap()
                .contains("ensures false")
        );
    }
}

#[test]
fn u64_proves_buffer_and_module_contracts() {
    prove_fixtures(
        "u64-contracts",
        &[ProofFixture {
            members: &[
                ("memcmp", "proved_may_loop"),
                ("module_runtime_attach", "proved"),
            ],
            with_rom: false,
            ann_suffix: "",
        }],
        "4G",
    );
}

#[test]
fn u64_rejects_missing_permissions_and_a_mutable_callback() {
    let dir = Scratch::new("u64-refusals");
    let bad = dir.path("bad.ann");
    for (name, from, to, why) in [
        ("memcmp", "4 ∣ p ∧ 4 ∣ q", "4 ∣ q", "+0x6"),
        ("module_runtime_attach", "n = 4", "n = 3", "+0x2"),
    ] {
        let source = std::fs::read_to_string(fixture_ann(name)).unwrap();
        assert!(source.contains(from));
        std::fs::write(&bad, source.replace(from, to)).unwrap();
        let out = nc(&[
            "safe",
            "check",
            &fixture_elf(),
            "--function",
            name,
            "--ann",
            &bad,
        ]);
        assert_eq!(out.status.code(), Some(1));
        assert!(
            stdout(&out).contains(why) && stdout(&out).contains("[load]"),
            "{}",
            stdout(&out)
        );
    }
    let ann = root().join("tests/rv32/negative/mbedtls_platform_zeroize.ann");
    let out = nc(&[
        "safe",
        "check",
        &fixture_elf(),
        "--function",
        "mbedtls_platform_zeroize",
        "--ann",
        ann.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stdout(&out).contains("+0x16") && stdout(&out).contains("[call]"),
        "{}",
        stdout(&out)
    );
}

#[test]
fn u64_batch_does_not_propagate_an_unreachable_assertion() {
    let dir = Scratch::new("u64-dead-assert");
    if !proof_project_ready("u64-dead-assert", &dir) {
        return;
    }
    let out = nc(&[
        "safe",
        "batch",
        &fixture_elf(),
        "--ann-dir",
        root().join("tests/rv32/fixtures").to_str().unwrap(),
        "--infer",
        "--prove",
        "--batch-size",
        "6",
        "--function",
        "intr_handler_get",
        "--function",
        "intr_handler_set",
        "--function",
        "intr_get_item.part.0",
    ]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let rows = doc["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for row in rows {
        if row["function"] == "intr_get_item.part.0" {
            assert_eq!(row["result"], "proved_may_stop");
        } else {
            assert_eq!(row["result"], "proved", "{row}");
            assert!(row["proof"].get("stops").is_none());
        }
    }
}

#[test]
fn batch_u78_preserves_live_calls_into_a_static_cycle() {
    let dir = Scratch::new("batch-u78");
    if !proof_project_ready("batch-u78", &dir) {
        return;
    }
    let heap = "esp_heap_adjust_alignment_to_hw";
    let cache = "esp_cache_get_alignment";
    let elf = fixture_elf();
    let rom = rom_elf();
    let fx = std::path::Path::new(&elf).parent().unwrap();
    let supplied = nc(&[
        "safe",
        "batch",
        &elf,
        "--rom",
        &rom,
        "--ann-dir",
        fx.to_str().unwrap(),
        "--function",
        heap,
        "--function",
        cache,
    ]);
    assert!(supplied.status.success(), "{}", stderr(&supplied));
    let checked: serde_json::Value = serde_json::from_slice(&supplied.stdout).unwrap();
    assert_eq!(checked["counts"]["checked"], 2);
    let out = nc(&[
        "safe",
        "batch",
        &elf,
        "--rom",
        &rom,
        "--infer",
        "--ann-dir",
        fx.to_str().unwrap(),
        "--function",
        heap,
        "--function",
        cache,
        "--prove",
        "--mem",
        "4G",
    ]);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        doc["counts"],
        serde_json::json!({"proved":1,"proved_may_loop":1})
    );
    for row in doc["rows"].as_array().unwrap() {
        assert_eq!(row["omitted_cyclic_dependencies"], true);
        assert!(row["annotations"][cache].is_string());
        assert!(row["annotations"].get("esp_log").is_none());
        assert_eq!(
            row["result"],
            if row["function"] == heap {
                "proved_may_loop"
            } else {
                "proved"
            }
        );
    }
}

#[test]
fn u78_stack_facts_do_not_imply_arbitrary_preconditions() {
    let dir = tempfile::tempdir().unwrap();
    let elf = fixture_elf();
    let rom = rom_elf();
    let names = "esp_heap_adjust_alignment_to_hw esp_cache_get_alignment cache_hal_get_cache_line_size Cache_Get_Line_Size esp_mspi_get_alignment esp_ptr_external_ram esp_efuse_is_flash_encryption_enabled efuse_hal_flash_encryption_enabled";
    for (name, old, new, rule) in [
        ("esp_cache_get_alignment", "4 ∣ p", "8 ∣ p", "[call]"),
        ("esp_cache_get_alignment", ", p ≠ 0", "", "[call]"),
        (
            "esp_heap_adjust_alignment_to_hw",
            "stack 64",
            "stack 48",
            "[call]",
        ),
    ] {
        let path = dir.path().join(format!("{name}.ann"));
        let ann = std::fs::read_to_string(fixture_ann(name)).unwrap();
        assert!(ann.contains(old));
        std::fs::write(&path, ann.replace(old, new)).unwrap();
        let mut args = vec![
            "safe".to_string(),
            "check".into(),
            elf.clone(),
            "--rom".into(),
            rom.clone(),
        ];
        for member in names.split_whitespace() {
            args.extend([
                "--function".into(),
                member.into(),
                "--ann".into(),
                if member == name {
                    path.to_str().unwrap().into()
                } else {
                    fixture_ann(member)
                },
            ]);
        }
        let out = nc(&args.iter().map(String::as_str).collect::<Vec<_>>());
        let text = format!("{} {}", stdout(&out), stderr(&out));
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(text.contains(rule), "{text}");
    }
}

#[test]
fn batch_u71_selects_a_rom_variant_for_the_caller() {
    let elf = fixture_elf();
    let out = nc(&[
        "safe",
        "batch",
        &elf,
        "--rom",
        &rom_elf(),
        "--ann-dir",
        std::path::Path::new(&elf)
            .parent()
            .unwrap()
            .to_str()
            .unwrap(),
        "--function",
        "_fstat_r",
        "--variant",
        "_fstat_r=tail8",
    ]);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let row = &doc["rows"][0];
    assert_eq!(row["result"], "checked");
    assert_eq!(
        row["annotations"]["rom:memset"],
        std::fs::read_to_string(fixture_ann("memset.tail8.rom")).unwrap()
    );
}

#[test]
fn batch_rom_roots_are_separate_from_firmware() {
    let elf = fixture_elf();
    let rom = rom_elf();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().to_str().unwrap();
    std::fs::copy(fixture_ann("__ashrdi3"), tmp.path().join("__ashrdi3.ann")).unwrap();
    let args = ["safe", "batch", &elf, "--ann-dir", dir, "--rom-roots"];
    assert!(!nc(&args).status.success());
    let mut cmd = args.to_vec();
    cmd.extend(["--rom", &rom]);
    let out = nc(&cmd);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["roots"], "rom");
    let rows = doc["rows"].as_array().unwrap();
    assert!(
        rows.iter()
            .all(|r| r["function"].as_str().unwrap().starts_with("rom:"))
    );
    assert!(
        rows.iter()
            .any(|r| r["function"] == "rom:__ashrdi3" && r["result"] == "checked")
    );
    cmd.extend(["--function", "nc_sum"]);
    assert!(!nc(&cmd).status.success());
}

#[test]
fn batch_rechecks_variant_closures() {
    let elf = fixture_elf();
    let rom = rom_elf();
    let dir = std::path::Path::new(&elf)
        .parent()
        .unwrap()
        .to_str()
        .unwrap();
    let args = [
        "safe",
        "batch",
        &elf,
        "--rom",
        &rom,
        "--ann-dir",
        dir,
        "--function",
        "fstat",
        "--variant",
    ];
    let mut cmd = args.to_vec();
    cmd.extend([
        "fstat=all-fd.tail8",
        "--function",
        "xQueueReceiveFromISR",
        "--variant",
        "xQueueReceiveFromISR=empty",
        "--function",
        "xQueueGenericCreateStatic",
        "--variant",
        "xQueueGenericCreateStatic=rtos",
    ]);
    let out = nc(&cmd);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["roots"], "selected");
    for (name, ann) in [
        ("_fstat_r", "_fstat_r.all-fd.tail8"),
        ("rom:memset", "memset.tail8.rom"),
        ("xQueueReceiveFromISR", "xQueueReceiveFromISR.empty"),
    ] {
        let text = std::fs::read_to_string(fixture_ann(ann)).unwrap();
        assert!(
            doc["rows"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["annotations"][name] == text)
        );
    }
    let queue = doc["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["function"] == "xQueueGenericCreateStatic")
        .unwrap();
    assert!(queue["annotations"]["vPortClearInterruptMaskFromISR"].is_string());
    assert!(queue["annotations"]["xTaskRemoveFromEventList"].is_null());
    // A missing live transitive dependency must still block the root.
    let tmp = tempfile::tempdir().unwrap();
    for ann in [
        "xQueueGenericCreateStatic.rtos",
        "xQueueGenericReset.rtos",
        "vListInitialise",
        "vPortEnterCritical",
        "vPortExitCritical",
    ] {
        std::fs::copy(fixture_ann(ann), tmp.path().join(format!("{ann}.ann"))).unwrap();
    }
    let check_queue = || {
        nc(&[
            "safe",
            "batch",
            &elf,
            "--ann-dir",
            tmp.path().to_str().unwrap(),
            "--function",
            "xQueueGenericCreateStatic",
            "--variant",
            "xQueueGenericCreateStatic=rtos",
        ])
    };
    let missing = check_queue();
    assert_eq!(missing.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&missing.stdout).unwrap();
    assert_eq!(report["rows"][0]["result"], "blocked");
    let dep = "vPortClearInterruptMaskFromISR";
    std::fs::copy(fixture_ann(dep), tmp.path().join(format!("{dep}.ann"))).unwrap();
    assert!(check_queue().status.success());
    for invalid in ["fstat=..", "fstat=tail8.", "fstat=a..b", "fstat=../tail8"] {
        let mut cmd = args.to_vec();
        cmd.push(invalid);
        assert!(stderr(&nc(&cmd)).contains("invalid variant"));
    }
}

#[test]
#[ignore = "kernel check of both ROM division routines requires a large memory budget"]
fn safe_prove_u87_rom_division() {
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("proof.jsonl");
    let out = nc(&[
        "safe",
        "prove",
        &fixture_elf(),
        "--rom",
        &rom_elf(),
        "--function",
        "rtc_time_us_to_slowclk",
        "--ann",
        &fixture_ann("rtc_time_us_to_slowclk"),
        "--function",
        "rom:__udivdi3",
        "--ann",
        &fixture_ann("__udivdi3.rom"),
        "--function",
        "rom:__umoddi3",
        "--ann",
        &fixture_ann("__umoddi3.rom"),
        "--mem",
        "64G",
        "--timeout",
        "600",
        "--out",
        log.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let mut names = Vec::new();
    for line in std::fs::read_to_string(log).unwrap().lines() {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        assert_eq!(row["result"], "proved");
        assert_eq!(
            row["axioms"],
            serde_json::json!(["propext", "Classical.choice", "Quot.sound"])
        );
        assert!(
            row.get("assumes")
                .is_none_or(|v| v.as_array().unwrap().is_empty())
        );
        names.push(row["function"].as_str().unwrap().to_owned());
    }
    names.sort();
    assert_eq!(
        names,
        [
            "__call___udivdi3",
            "__call___umoddi3",
            "rom:__udivdi3",
            "rom:__umoddi3",
            "rtc_time_us_to_slowclk"
        ]
    );
}

#[test]
fn safe_prove_u94_lower_rom_helpers() {
    let dir = Scratch::new("u94");
    if !proof_project_ready("u94", &dir) {
        return;
    }
    let log = dir.path("proof.jsonl");
    let out = nc(&[
        "safe",
        "prove",
        &fixture_elf(),
        "--rom",
        &rom_elf(),
        "--function",
        "rom:uart_hal_enable_autobaud",
        "--ann",
        &fixture_ann("uart_hal_enable_autobaud.rom"),
        "--function",
        "rom:uart_ll_update",
        "--ann",
        &fixture_ann("uart_ll_update.rom"),
        "--mem",
        "4G",
        "--timeout",
        "180",
        "--out",
        &log,
    ]);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let rows: Vec<serde_json::Value> = std::fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|r| r["result"] == "proved_may_loop"));
}

#[test]
fn batch_root_variant_must_prove_the_cycle_unreachable() {
    let elf = fixture_elf();
    let rom = rom_elf();
    let dir = std::path::Path::new(&elf).parent().unwrap();
    let run = |folder: &std::path::Path| {
        nc(&[
            "safe",
            "batch",
            &elf,
            "--rom",
            &rom,
            "--ann-dir",
            folder.to_str().unwrap(),
            "--function",
            "esp_log_is_tag_loggable",
            "--variant",
            "esp_log_is_tag_loggable=guard",
        ])
    };
    let out = run(dir);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["counts"]["checked"], 1);

    // A file with the right name cannot by itself justify omitting a live call.
    let tmp = tempfile::tempdir().unwrap();
    let name = "esp_log_is_tag_loggable.guard.ann";
    let ann = std::fs::read_to_string(dir.join(name)).unwrap();
    std::fs::write(tmp.path().join(name), ann.replace("a1: int(0)", "a1: int")).unwrap();
    let out = run(tmp.path());
    assert_eq!(
        out.status.code(),
        Some(1),
        "{} {}",
        stdout(&out),
        stderr(&out)
    );
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["counts"]["blocked"], 1);
}

#[test]
fn safe_prove_lends_the_last_exclusive_store() {
    let name = "safe_prove_lends_the_last_exclusive_store";
    let dir = Scratch::new(name);
    let Some(lld) = common::tool("LD_LLD", &["ld.lld", "ld.lld-20", "ld.lld-19", "ld.lld-18"])
    else {
        common::rv32_missing(name, "ld.lld");
        return;
    };
    if !proof_project_ready(name, &dir) {
        return;
    }
    let src = dir.path("relay.s");
    let obj = dir.path("relay.o");
    let elf = dir.path("relay.elf");
    std::fs::write(
        &src,
        r#"
.text
.globl relay, forward, read_word
.type relay,@function
relay:
  addi sp, sp, -16
  sw ra, 12(sp)
  sw a1, 0(a0)
  jal ra, read_word
  lw ra, 12(sp)
  addi sp, sp, 16
  ret
.size relay, .-relay
.type forward,@function
forward:
  sw a1, 0(a0)
  j read_word
.size forward, .-forward
.type read_word,@function
read_word:
  lw a0, 0(a0)
  ret
.size read_word, .-read_word
"#,
    )
    .unwrap();
    let build = Command::new(clang())
        .args([
            "--target=riscv32-unknown-elf",
            "-march=rv32imc",
            "-mabi=ilp32",
            "-c",
            &src,
            "-o",
            &obj,
        ])
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", stderr(&build));
    let link = Command::new(lld)
        .args([
            "-m",
            "elf32lriscv",
            "--entry=relay",
            "-Ttext=0x42000000",
            &obj,
            "-o",
            &elf,
        ])
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", stderr(&link));
    let reader = dir.path("read_word.ann");
    for caller in ["relay", "forward"] {
        let ann = dir.path("caller.ann");
        std::fs::write(&ann, format!("#: fn {caller} [p, v] in a0: int(p), a1: int(v) borrow p ↦ bytes[4] rw {{0: int(7)}} -> {{}} where 4 | p out a0: int(v) stack 16\n")).unwrap();
        let mut args = [
            "safe",
            "prove",
            &elf,
            "--function",
            caller,
            "--ann",
            &ann,
            "--function",
            "read_word",
            "--ann",
            &reader,
        ];
        let contract = "#: fn read_word [p, v] in a0: int(p), a1: int(v) borrow p ↦ bytes[4] ro {0: int(v)} where 4 | p out a0: int(v) stack 0\n";
        std::fs::write(&reader, contract).unwrap();
        let ok = nc(&args);
        assert!(
            ok.status.success() && stdout(&ok).contains(&format!("{caller}: proved")),
            "{} {}",
            stdout(&ok),
            stderr(&ok)
        );
        std::fs::write(
            &reader,
            contract
                .replace("0: int(v)", "0: int(7)")
                .replace("out a0: int(v)", "out a0: int(7)"),
        )
        .unwrap();
        args[1] = "check";
        let bad = nc(&args);
        assert_eq!(
            bad.status.code(),
            Some(1),
            "{} {}",
            stdout(&bad),
            stderr(&bad)
        );
        assert!(format!("{} {}", stdout(&bad), stderr(&bad)).contains("[call]"));
    }
}
