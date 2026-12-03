//! The Rust RV32 checker and the Lean one decide the same record.
//!
//! For each function of the ESP32-C61 fixture (`tests/rv32/fixtures/esp32c61.elf`) with its
//! `.ann` file, and for `.ann` variants that Rust rejects, the record Rust decided is written as
//! a Lean module (`rv32::lean::module`) and `lake env lean` runs the Lean checker on it
//! (`decide +kernel`):
//!
//! * where Rust says `checked`, the module states `fn.check code = true` and `Meets` by
//!   `Fn.check_sound`, and `#print axioms` must show only the standard three;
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

use nocompiler_typed::rv32::{check_function, lean};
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
        let text = lean::module(&checked.record, &checked.code, &checked.outcome, &module);
        let file = dir.path().join(format!("{module}.lean"));
        std::fs::write(&file, &text).unwrap();
        let run = lean_check(&lake, &file);
        let axioms_ok = run
            .output
            .contains("depends on axioms: [propext, Classical.choice, Quot.sound]");
        let agrees = run.ok && (axioms_ok == rust);
        eprintln!(
            "{name} ({label}): rust {}, lean {}",
            if rust { "checked" } else { "rejected" },
            if agrees { "agrees" } else { "DISAGREES" }
        );
        if rust {
            accepted += 1;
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
    assert!(
        failures.is_empty(),
        "Lean and Rust differ:\n{}",
        failures.join("\n\n")
    );
    // not vacuous: the three functions and the variants were all run
    assert_eq!(accepted, 3);
    assert!(rejected >= 10, "{rejected}");
}
