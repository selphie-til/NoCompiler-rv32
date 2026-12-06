//! `nocompiler_rv::rv32` against the Lean decoders in `lean/NoCompiler/RV32`.
//!
//! The Rust decoder is run on every 16-bit parcel and on a large set of 32-bit
//! words; the Lean decoders (`decodeC`, `CInstr.expand`, `decode`, `decodeAt`) are
//! run on the same inputs by `scripts/rv32/DumpTerm.lean`, through
//! `lake env lean --run` from `lean/`. The answers are compared whole: the
//! compressed form, its expansion, the base instruction and the length, as Lean
//! terms. Instruction semantics are not involved.
//!
//! Without `lake` and the built Lean project (`lake build NoCompiler.RV32.Compressed`) the
//! Lean test prints `SKIPPED rv32 ...` and passes, unless NOCOMPILER_REQUIRE_RV32_ORACLES=1,
//! which makes it fail (tests/common). LAKE overrides the `lake` command.

mod common;

use nocompiler_rv::rv32::*;
use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

/// splitmix64: a seeded, portable generator.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn bits(&mut self, n: u32) -> u32 {
        (self.next() >> (64 - n)) as u32
    }
}

/// One question for Lean, the answer Rust gives, and the group it counts under.
struct Case {
    group: &'static str,
    line: String,
    want: String,
}

fn term<T: std::fmt::Display>(x: Option<T>) -> String {
    x.map_or_else(|| "-".to_string(), |x| x.to_string())
}

fn case_c(cases: &mut Vec<Case>, group: &'static str, h: u16) {
    let want = term(decode_c(h).map(|c| format!("{} | {}", c.lean(), c.expand().lean())));
    cases.push(Case {
        group,
        line: format!("c {h}"),
        want,
    });
}

fn case_w(cases: &mut Vec<Case>, group: &'static str, w: u32) {
    cases.push(Case {
        group,
        line: format!("w {w}"),
        want: term(decode(w).map(|i| i.lean())),
    });
}

fn case_d(cases: &mut Vec<Case>, group: &'static str, lo: u16, hi: Option<u16>) {
    let hi_s = hi.map_or("-".to_string(), |h| h.to_string());
    cases.push(Case {
        group,
        line: format!("d {lo} {hi_s}"),
        want: term(decode_at(lo, hi).map(|d| format!("{} {}", d.len, d.instr.lean()))),
    });
}

/// A word built field by field, so every opcode, funct3 and funct7 meets
/// `fill` in the remaining fields (rd, rs1, and the low five bits of funct7's
/// neighbour, rs2).
fn word(f7: u32, rs2_rs1: u32, f3: u32, rd: u32, opc: u32) -> u32 {
    f7 << 25 | rs2_rs1 << 15 | f3 << 12 | rd << 7 | opc
}

fn build_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    let mut rng = Rng(0x7a32_0c61);

    // Every parcel. The compressed ones also have their C-form and expansion compared,
    // and are fetched with and without a following parcel (which must not matter).
    // The 32-bit prefixes are fetched with no second parcel (none) and a random one.
    for lo in 0..=u16::MAX {
        let hi = rng.bits(16) as u16;
        if lo & 3 != 3 {
            case_c(&mut cases, "parcel decodeC", lo);
            case_d(&mut cases, "parcel decodeAt, 16-bit", lo, None);
            case_d(&mut cases, "parcel decodeAt, 16-bit", lo, Some(hi));
        } else {
            case_d(&mut cases, "parcel decodeAt, 32-bit prefix", lo, None);
            case_d(&mut cases, "parcel decodeAt, 32-bit prefix", lo, Some(hi));
        }
    }

    // Every opcode, funct3 and funct7 (all of 7, 3 and 7 bits, not only the ones the
    // profile uses), each with the other fields all zero, all one and two random fills.
    let mut sweep = Vec::new();
    for opc in 0..128u32 {
        for f3 in 0..8u32 {
            for f7 in 0..128u32 {
                for (rs, rd) in [
                    (0, 0),
                    (0x3ff, 0x1f),
                    (rng.bits(10), rng.bits(5)),
                    (rng.bits(10), rng.bits(5)),
                ] {
                    sweep.push(word(f7, rs, f3, rd, opc));
                }
            }
        }
    }
    for &w in &sweep {
        case_w(&mut cases, "sweep decode", w);
    }
    // The same words through the fetch: low parcel, then high parcel.
    for &w in sweep.iter().step_by(4) {
        case_d(
            &mut cases,
            "sweep decodeAt",
            w as u16,
            Some((w >> 16) as u16),
        );
    }

    // Seeded random words: arbitrary 32-bit patterns, half of them forced to the
    // 32-bit length encoding so they reach the opcode match.
    for i in 0..200_000u32 {
        let mut w = rng.bits(32);
        if i % 2 == 0 {
            w |= 3;
            if (w >> 2) & 7 == 7 {
                w &= !(1 << 3);
            }
        }
        case_w(&mut cases, "random decode", w);
        if i % 4 == 0 {
            case_d(
                &mut cases,
                "random decodeAt",
                w as u16,
                Some((w >> 16) as u16),
            );
        }
    }
    cases
}

fn lean_answers(cases: &[Case]) -> Vec<String> {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.join("../..").canonicalize().unwrap();
    let lake = common::lake().expect("checked by the caller");
    let mut child = Command::new(&lake)
        .args(["env", "lean", "--run"])
        .arg(root.join("scripts/rv32/DumpTerm.lean"))
        // lean-toolchain lives in lean/; elan has no default toolchain in CI.
        .current_dir(root.join("lean"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run `{lake}` (set LAKE): {e}"));
    let mut input = String::new();
    for c in cases {
        input.push_str(&c.line);
        input.push('\n');
    }
    let mut stdin = child.stdin.take().unwrap();
    // Write on another thread so a full stdout pipe cannot stall the writer.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "lean exited with {}: {}",
        out.status,
        &stderr[stderr.len().saturating_sub(2000)..]
    );
    let lines: Vec<String> = stdout.lines().map(str::to_string).collect();
    assert_eq!(
        lines.len(),
        cases.len(),
        "lean answered {} of {} questions: {}",
        lines.len(),
        cases.len(),
        &stderr[stderr.len().saturating_sub(2000)..]
    );
    lines
}

#[test]
fn rust_decoder_agrees_with_lean() {
    if common::lake_or_skip("rust_decoder_agrees_with_lean").is_none() {
        return;
    }
    let cases = build_cases();
    let answers = lean_answers(&cases);

    // group -> (compared, in the profile)
    let mut groups: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    let mut diffs = Vec::new();
    for (c, got) in cases.iter().zip(&answers) {
        let g = groups.entry(c.group).or_default();
        g.0 += 1;
        g.1 += usize::from(c.want != "-");
        if *got != c.want {
            diffs.push(format!(
                "{}: `{}`: lean {got:?}, rust {:?}",
                c.group, c.line, c.want
            ));
        }
    }
    for (name, (n, some)) in &groups {
        eprintln!("{name}: {n} compared, {some} decode");
    }
    eprintln!("total: {} compared, {} differ", cases.len(), diffs.len());
    assert!(
        diffs.is_empty(),
        "{} of {} answers differ, first {}:\n{}",
        diffs.len(),
        cases.len(),
        diffs.len().min(25),
        diffs[..diffs.len().min(25)].join("\n")
    );
    // Not vacuous: the sweeps reach well into the profile.
    assert!(groups["parcel decodeC"].1 > 25_000);
    assert!(groups["sweep decode"].1 > 10_000);
    assert!(groups["random decode"].1 > 10_000);
}

// Known encodings, independent of Lean.

fn at(lo: u16, hi: Option<u16>) -> Option<(u8, String)> {
    decode_at(lo, hi).map(|d| (d.len, d.instr.asm_rel()))
}

#[test]
fn c_jal() {
    // c.jal 16 is jal ra, 16
    let d = decode_at(0x2801, None).unwrap();
    assert_eq!(d.len, 2);
    assert_eq!(d.instr, Instr::Jal(Reg(1), Imm::new(16, 21)));
    assert_eq!(d.instr.lean(), ".jal 1 0x000010#21");
    assert_eq!(decode_c(0x2801), Some(CInstr::Jal(Imm::new(16, 12))));
}

#[test]
fn c_addi16sp() {
    // c.addi16sp sp, -64 (llvm-mc)
    let c = decode_c(0x7139).unwrap();
    assert_eq!(c, CInstr::Addi16sp(Imm::new(0x3c0, 10)));
    assert_eq!(c.expand().asm_rel(), "addi sp, sp, -64");
    assert_eq!(at(0x7139, None), Some((2, "addi sp, sp, -64".to_string())));
}

#[test]
fn base_forms() {
    // add a0, a1, a2
    assert_eq!(
        at(0x8533, Some(0x00c5)),
        Some((4, "add a0, a1, a2".to_string()))
    );
    // lui tp, 32
    assert_eq!(
        at(0x0237, Some(0x0002)),
        Some((4, "lui tp, 32".to_string()))
    );
    // beq a0, a1, -4; sw a0, -8(sp); srai a0, a0, 31 (encodings from llvm-mc)
    assert_eq!(decode(0xfeb50ee3).unwrap().asm_rel(), "beq a0, a1, -4");
    assert_eq!(decode(0xfea12c23).unwrap().asm_rel(), "sw a0, -8(sp)");
    assert_eq!(decode(0x41f55513).unwrap().asm_rel(), "srai a0, a0, 31");
    assert_eq!(decode(0x41f55513).unwrap().asm(0x1000), "srai a0, a0, 31");
    assert_eq!(decode(0xfeb50ee3).unwrap().asm(0x1000), "beq a0, a1, 0xffc");
}

#[test]
fn outside_the_profile() {
    // the all-zero parcel is the defined illegal instruction
    assert_eq!(decode_c(0x0000), None);
    assert_eq!(decode_at(0x0000, None), None);
    // ecall, ebreak, mret, wfi, funct3 4 of SYSTEM, c.ebreak, fence, lr.w, a 48-bit prefix
    assert_eq!(decode(0x0000_0073), None);
    assert_eq!(decode_at(0x0073, Some(0x0000)), None);
    assert_eq!(decode(0x0010_0073), None);
    assert_eq!(decode(0x3020_0073), None);
    assert_eq!(decode(0x1050_0073), None);
    assert_eq!(decode(0x0000_4073), None);
    assert_eq!(decode_c(0x9002), None);
    assert_eq!(decode(0x0ff0_000f), None);
    assert_eq!(decode(0x1005_252f), None);
    assert_eq!(decode_at(0x001f, Some(0x1234)), None);
    // a 32-bit word with no second parcel
    assert_eq!(decode_at(0x8533, None), None);
    // shifts by 32 or more
    assert_eq!(decode(0x0200_1013), None);
    assert_eq!(decode_c(0x9001 | 0x1000), None);
}

#[test]
fn csr_forms() {
    // unit U19a: the Zicsr instructions decode, whatever the CSR number
    let d = |w| decode(w).map(|i| (i.lean(), i.asm_rel()));
    assert_eq!(
        d(0x3050_1073),
        Some((
            ".csr .rw 0 (.reg 0) 0x305#12".into(),
            "csrrw zero, 0x305, zero".into()
        ))
    );
    assert_eq!(
        d(0x3477_97f3),
        Some((
            ".csr .rw 15 (.reg 15) 0x347#12".into(),
            "csrrw a5, 0x347, a5".into()
        ))
    );
    assert_eq!(
        d(0x3004_65f3),
        Some((
            ".csr .rs 11 (.imm 0x08#5) 0x300#12".into(),
            "csrrsi a1, 0x300, 8".into()
        ))
    );
    assert_eq!(
        d(0xfb16_b673),
        Some((
            ".csr .rc 12 (.reg 13) 0xfb1#12".into(),
            "csrrc a2, 0xfb1, a3".into()
        ))
    );
    assert_eq!(at(0x2573, Some(0xc000)).map(|x| x.0), Some(4));
}

#[test]
fn imm_arithmetic() {
    assert_eq!(Imm::new(0x1fff, 13).signed(), -1);
    assert_eq!(Imm::new(0xfff, 12).sign_extend(21), Imm::new(0x1f_ffff, 21));
    assert_eq!(
        Imm::new(0x80, 8).zero_extend(12),
        Imm {
            value: 0x80,
            bits: 12
        }
    );
    assert_eq!(Imm::new(0x2f, 6).sign_extend(12).lean(), "0xfef#12");
    assert_eq!(Imm::new(5, 5).lean(), "0x05#5");
    assert_eq!(Imm::new(0x1ffff, 12).value, 0xfff);
}
