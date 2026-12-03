//! The Rust RV32 checker and the Lean one decide the same record.
//!
//! For each function of the ESP32-C61 fixture (`tests/rv32/fixtures/esp32c61.elf`) with its
//! `.ann` file, and for `.ann` variants that Rust rejects, the record Rust decided is written as
//! a Lean module (`rv32::lean::module`) and `lake env lean` runs the Lean checker on it
//! (`decide +kernel`):
//!
//! * where Rust says `checked`, the module states `fn.check code = true` and `Meets` by
//!   `Fn.check_sound`, and that some entry state satisfies the precondition (`pre_sat`, from the
//!   witness Rust found), and `#print axioms` must show only the standard three for each;
//!   a witness Lean refuses (a misaligned sp) makes the module fail;
//! * where Rust rejects, it states `fn.check code = false`, and that the conjuncts of `check`
//!   before the one Rust names hold and that one does not (the shape of the Lean negative tests
//!   in `lean/TypedTests/RV32Sum.lean`).
//!
//! If Lean disagrees the module does not elaborate, and the test prints Lean's message.
//!
//! Needs `lake` and a built `lean/` (`cd lean && lake build NoCompiler`). Without them the test
//! prints `SKIPPED rv32 ...` and passes, unless NOCOMPILER_REQUIRE_RV32_ORACLES=1 (CI's `core`
//! job sets it), which makes it fail (tests/common, the helper of the other RV32 oracle tests).
//! LAKE overrides the `lake` command. Lean runs one file at a time (about 800 MB each).

#[path = "../../nocompiler-rv/tests/common/mod.rs"]
mod common;

use nocompiler_typed::rv32::{check_function, lean, witness};
use std::path::Path;
use std::process::Command;

fn fixture(name: &str) -> String {
    std::fs::read_to_string(common::root().join(format!("tests/rv32/fixtures/{name}.ann"))).unwrap()
}

fn mutate(text: &str, from: &str, to: &str) -> String {
    assert!(text.contains(from), "{from:?} is not in the .ann file");
    text.replacen(from, to, 1)
}

/// What Lean said of one module.
struct LeanRun {
    ok: bool,
    output: String,
}

fn lean_check(lake: &str, file: &Path) -> LeanRun {
    let out = Command::new(lake)
        .args(["env", "lean"])
        .arg(file)
        .current_dir(common::root().join("lean"))
        .output()
        .unwrap_or_else(|e| panic!("cannot run `{lake}` (set LAKE): {e}"));
    LeanRun {
        ok: out.status.success(),
        output: format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    }
}

/// (function, label, `.ann` text, Rust's verdict)
fn cases() -> Vec<(&'static str, &'static str, String, bool)> {
    let sum = fixture("nc_sum");
    let qmul = fixture("nc_qmul");
    let pixel = fixture("nc_pixel_index");
    let loop_inv =
        "[at .Lnc_sum_4]\n#: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i\n";
    vec![
        ("nc_sum", "accepted", sum.clone(), true),
        ("nc_qmul", "accepted", qmul.clone(), true),
        ("nc_pixel_index", "accepted", pixel.clone(), true),
        // accepted, with a witness that is not the all-zero valuation and a sp that is not the first
        (
            "nc_sum",
            "p and n fixed",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ p = 123456 ∧ n = 77"),
            true,
        ),
        (
            "nc_sum",
            "p in the top of memory",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ 4000000000 ≤ p"),
            true,
        ),
        (
            "nc_sum",
            "stack meets the first sp",
            mutate(
                &mutate(&sum, "4 ∣ p", "4 ∣ p ∧ p = 1082261000 ∧ n = 1000"),
                "stack  0",
                "stack  16",
            ),
            true,
        ),
        // nc_sum, the variants of lean/TypedTests/RV32Sum.lean and of the Rust tests
        (
            "nc_sum",
            "buffer 4 bytes short",
            mutate(&sum, "bytes[4n]", "bytes[4n - 4]"),
            false,
        ),
        (
            "nc_sum",
            "no alignment",
            mutate(&sum, "#:   where  4 ∣ p\n", ""),
            false,
        ),
        (
            "nc_sum",
            "half alignment",
            mutate(&sum, "4 ∣ p", "2 ∣ p"),
            false,
        ),
        (
            "nc_sum",
            "constant measure",
            mutate(&sum, "decreases n − i", "decreases n"),
            false,
        ),
        (
            "nc_sum",
            "growing measure",
            mutate(&sum, "decreases n − i", "decreases i"),
            false,
        ),
        (
            "nc_sum",
            "no loop annotation",
            mutate(&sum, loop_inv, ""),
            false,
        ),
        (
            "nc_sum",
            "no loop facts",
            mutate(&sum, "where 0 ≤ i ≤ n ", ""),
            false,
        ),
        (
            "nc_sum",
            "wrong register type at the head",
            mutate(
                &sum,
                "a5: int(i), a4: int",
                "a5: int(i), a4: int, a0: int(i)",
            ),
            false,
        ),
        (
            "nc_sum",
            "read-write borrow",
            mutate(&sum, "bytes[4n] ro", "bytes[4n] rw"),
            false,
        ),
        // nc_qmul, nc_pixel_index
        (
            "nc_qmul",
            "exit constraint false",
            mutate(&qmul, "out  a0: int", "out  a0: int where false"),
            false,
        ),
        (
            "nc_qmul",
            "out register never typed",
            mutate(&qmul, "out  a0: int", "out  a0: int, a2: int"),
            false,
        ),
        (
            "nc_pixel_index",
            "wrong exit constraint",
            mutate(&pixel, "out  a0: int", "out  a0: int(r) where r = x"),
            false,
        ),
    ]
}

#[test]
fn lean_decides_what_rust_decides() {
    let Some(lake) = common::lake_or_skip("lean_decides_what_rust_decides") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    // the Lean project must be built: the modules import NoCompiler.RV32.Sound.Main
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Main\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_decides_what_rust_decides",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let elf = std::fs::read(common::root().join("tests/rv32/fixtures/esp32c61.elf")).unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    let mut failures = Vec::new();
    for (i, (name, label, ann, want)) in cases().into_iter().enumerate() {
        let checked = check_function(&elf, name, &ann)
            .unwrap_or_else(|e| panic!("{name} ({label}): no record: {e:?}"));
        let rust = checked.outcome.accepted();
        assert_eq!(
            rust, want,
            "{name} ({label}): Rust said {rust}, expected {want}"
        );
        let module = format!("Agree{i}");
        let wit = rust.then(|| {
            witness::find(&checked.record)
                .unwrap_or_else(|e| panic!("{name} ({label}): no witness: {e}"))
        });
        let text = lean::module(
            &checked.record,
            &checked.code,
            &checked.outcome,
            wit.as_ref(),
            &module,
        );
        let file = dir.path().join(format!("{module}.lean"));
        std::fs::write(&file, &text).unwrap();
        let run = lean_check(&lake, &file);
        let std = "depends on axioms: [propext, Classical.choice, Quot.sound]";
        let axioms_ok = ["meets", "pre_sat", "proved"]
            .iter()
            .all(|t| run.output.contains(&format!("{module}.{t}' {std}")));
        let agrees = run.ok && (axioms_ok == rust);
        eprintln!(
            "{name} ({label}): rust {}, lean {}",
            if rust { "checked" } else { "rejected" },
            if agrees { "agrees" } else { "DISAGREES" }
        );
        if rust {
            accepted += 1;
            // a witness Lean refuses is not a proof of `pre_sat`
            let w = wit.as_ref().unwrap();
            let sp = format!("sp := 0x{:08x}#32", w.sp);
            assert!(text.contains(&sp), "{name} ({label})");
            let skewed = text.replacen(&sp, &format!("sp := 0x{:08x}#32", w.sp | 1), 1);
            let file = dir.path().join(format!("{module}_skewed.lean"));
            std::fs::write(&file, skewed).unwrap();
            let bad = lean_check(&lake, &file);
            if bad.ok || !bad.output.contains("fn.satOk wit = true") {
                failures.push(format!(
                    "{name} ({label}): Lean accepted a witness with a misaligned sp:\n{}",
                    bad.output.lines().take(10).collect::<Vec<_>>().join("\n")
                ));
            }
        } else {
            rejected += 1;
        }
        if !agrees {
            // keep the module for inspection
            let keep = std::env::temp_dir().join(format!("nocompiler-rv32-{module}.lean"));
            let _ = std::fs::write(&keep, &text);
            failures.push(format!(
                "{name} ({label}): rust {rust}; lean exit ok={} axioms={axioms_ok}; module kept at {}\n{}",
                run.ok,
                keep.display(),
                run.output.lines().take(30).collect::<Vec<_>>().join("\n")
            ));
        }
    }
    // an unsatisfiable precondition: Rust accepts the record, no witness exists, and Lean refuses
    // a forged one (the entry constraint is false under every valuation), so `pre_sat` cannot be
    // proved and the module is not accepted
    let contradiction = fixture("nc_sum_contradiction");
    let checked = check_function(&elf, "nc_sum", &contradiction).unwrap();
    assert!(checked.outcome.accepted());
    assert!(witness::find(&checked.record).is_err());
    let forged = witness::Witness {
        vals: vec![(0, 0), (1, 0)],
        sp: 0x4082_0000,
        ra: checked
            .code
            .base
            .wrapping_add(2 * checked.record.size as u32),
    };
    let text = lean::module(
        &checked.record,
        &checked.code,
        &checked.outcome,
        Some(&forged),
        "Contradiction",
    );
    let file = dir.path().join("Contradiction.lean");
    std::fs::write(&file, &text).unwrap();
    let run = lean_check(&lake, &file);
    assert!(
        !run.ok && run.output.contains("fn.satOk wit = true"),
        "Lean accepted pre_sat for `0 < 0`:\n{}",
        run.output
    );
    assert!(
        failures.is_empty(),
        "Lean and Rust differ:\n{}",
        failures.join("\n\n")
    );
    // not vacuous: the three functions and the variants were all run
    assert_eq!(accepted, 6);
    assert!(rejected >= 10, "{rejected}");
}
