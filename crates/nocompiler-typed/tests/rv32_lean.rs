//! The Rust RV32 checker and the Lean one decide the same record.
//!
//! For each function of the ESP32-C61 fixture (`tests/rv32/fixtures/esp32c61.elf`) with its
//! `.ann` file, and for `.ann` variants that Rust rejects, the record Rust decided is written as
//! a Lean module (`rv32::lean::module`) and `lake env lean` runs the Lean checker on it
//! (`decide +kernel`):
//!
//! * where Rust says `checked`, the module states `fn.check code = true` and `Meets` by
//!   `Fn.check_sound`, and that some entry state satisfies the precondition and that what the
//!   run may write is clear of the code (`pre_sat`, from the witness Rust found), and
//!   `#print axioms` must show only the standard three for each; a witness Lean refuses (a
//!   misaligned sp, a read-write range over the code or over another range) makes the module
//!   fail;
//! * where Rust rejects, it states `fn.check code = false`, and that the conjuncts of `check`
//!   before the one Rust names hold and that one does not (the shape of the Lean negative tests
//!   in `lean/TypedTests/RV32Sum.lean`).
//!
//! If Lean disagrees the module does not elaborate, and the test prints Lean's message.
//!
//! Needs `lake` and a built `lean/` (`cd lean && lake build NoCompiler`). Without them the test
//! prints `SKIPPED rv32 ...` and passes, unless NOCOMPILER_REQUIRE_RV32_ORACLES=1 (CI's `core`
//! job sets it), which makes it fail (tests/common, the helper of the other RV32 oracle tests).
//! LAKE overrides the `lake` command. The modules are batched into two Lean files, run one at a
//! time (peak about 1 GB for the largest process, measured on macOS).

#[path = "arith/mod.rs"]
mod arith;
#[path = "backtail/mod.rs"]
mod backtail;
#[path = "cmp/mod.rs"]
mod cmp;
#[path = "../../nocompiler-rv/tests/common/mod.rs"]
mod common;
#[path = "csr/mod.rs"]
mod csr;
#[path = "frames/mod.rs"]
mod frames;
#[path = "io/mod.rs"]
mod io;
#[path = "noreturn/mod.rs"]
mod noreturn;

use nocompiler_typed::rv32::{check_code, check_function, lean, witness};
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

/// The two-range variant of the `vListInitialiseItem` signature: `q` in a1, 8 bytes.
fn two_borrows(text: &str) -> String {
    text.replace("[p]", "[p, q]")
        .replace("in     a0: int(p)", "in     a0: int(p), a1: int(q)")
        .replace(
            "borrow p ↦ bytes[20] rw",
            "borrow p ↦ bytes[20] rw, q ↦ bytes[8] rw",
        )
}

/// (function, label, `.ann` text, Rust's verdict)
fn cases() -> Vec<(&'static str, &'static str, String, bool)> {
    let sum = fixture("nc_sum");
    let qmul = fixture("nc_qmul");
    let pixel = fixture("nc_pixel_index");
    let item = fixture("vListInitialiseItem");
    let list = fixture("vListInitialise");
    let loop_inv =
        "[at .Lnc_sum_4]\n#: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i\n";
    let mut v = vec![
        ("nc_sum", "accepted", sum.clone(), true),
        ("nc_qmul", "accepted", qmul.clone(), true),
        ("nc_pixel_index", "accepted", pixel.clone(), true),
        // accepted, with a witness that is not the all-zero valuation and a sp that is not the first
        // (p in a short interval: one address is a pinned borrow, refused since U15a)
        (
            "nc_sum",
            "p in an interval, n fixed",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ 123456 ≤ p ∧ p ≤ 123460 ∧ n = 77"),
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
                &mutate(
                    &sum,
                    "4 ∣ p",
                    "4 ∣ p ∧ 1082261000 ≤ p ∧ p ≤ 1082261004 ∧ n = 1000",
                ),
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
        // read-write borrows (unit U7): loads read them, stores write them
        (
            "nc_sum",
            "read-write borrow",
            mutate(&sum, "bytes[4n] ro", "bytes[4n] rw"),
            true,
        ),
        (
            "nc_sum",
            "heap borrow",
            mutate(&sum, "bytes[4n] ro", "bytes[4n] rw heap"),
            false,
        ),
        // exit fields other than the entry ones (unit U18a): refused by both, structurally
        (
            "nc_sum",
            "borrow with other exit fields",
            mutate(
                &sum,
                "bytes[4n] ro",
                "bytes[4n] ro {0: int(0)} -> {0: int(1)}",
            ),
            false,
        ),
        ("vListInitialiseItem", "accepted", item.clone(), true),
        ("vListInitialise", "accepted", list.clone(), true),
        (
            "vListInitialise",
            "range apart from the code",
            mutate(&list, "4 ∣ p", "4 ∣ p ∧ 1107341944 ≤ p"),
            true,
        ),
        (
            "vListInitialiseItem",
            "two read-write ranges",
            two_borrows(&item),
            true,
        ),
        (
            "vListInitialiseItem",
            "store to a read-only range",
            mutate(&item, "bytes[20] rw", "bytes[20] ro"),
            false,
        ),
        (
            "vListInitialiseItem",
            "store out of range",
            mutate(&item, "↦ bytes[20]", "↦ bytes[16]"),
            false,
        ),
        (
            "vListInitialise",
            "last store out of range",
            mutate(&list, "↦ bytes[20]", "↦ bytes[16]"),
            false,
        ),
        (
            "vListInitialise",
            "range after the pointer",
            mutate(&list, "borrow p ↦", "borrow p + 4 ↦"),
            false,
        ),
        (
            "vListInitialiseItem",
            "store misaligned",
            mutate(&item, "4 ∣ p", "2 ∣ p"),
            false,
        ),
        // exit fields other than the entry ones are refused by both, structurally (unit U18a); the
        // word fields both accept are among the U18b cases at the end
        (
            "vListInitialiseItem",
            "borrow with other exit fields",
            mutate(
                &item,
                "bytes[20] rw",
                "bytes[20] rw {0: int(0)} -> {0: int(1)}",
            ),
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
        // stack frames (unit U8): hand-written parcel sequences (tests/frames/mod.rs), the ones of
        // lean/TypedTests/RV32Frame.lean
        ("frame", "accepted", frames::ann("frame", 16), true),
        (
            "frame_loop",
            "accepted",
            frames::ann("frame_loop", 16),
            true,
        ),
        ("below", "store below sp", frames::ann("below", 32), false),
        (
            "after_restore",
            "load below sp",
            frames::ann("after_restore", 16),
            false,
        ),
        (
            "relower",
            "slot gone after sp is raised",
            frames::ann("relower", 16),
            false,
        ),
        (
            "byte_over",
            "byte store over the slot",
            frames::ann("byte_over", 16),
            false,
        ),
        (
            "no_restore",
            "s0 not restored",
            frames::ann("no_restore", 16),
            false,
        ),
        (
            "frame_stack8",
            "frame larger than stack",
            frames::ann("frame_stack8", 8),
            false,
        ),
        (
            "misaligned",
            "misaligned word store",
            frames::ann("misaligned", 16),
            false,
        ),
        (
            "frame",
            "frame without a stack",
            frames::ann("frame", 0),
            false,
        ),
        // (unit U15c) no instruction writes gp, even one that puts it back
        ("gp_write", "gp written", frames::ann("gp_write", 0), false),
        (
            "gp_restore",
            "gp written and put back",
            frames::ann("gp_restore", 0),
            false,
        ),
        ("gp_load", "gp loaded", frames::ann("gp_load", 0), false),
        (
            "gp_auipc",
            "gp written by auipc",
            frames::ann("gp_auipc", 0),
            false,
        ),
    ];
    // the arithmetic rules (unit U10): every program with its claim, and the variants that claim more
    for name in arith::NAMES {
        v.push((name, "arithmetic rule", arith::ann(name), true));
    }
    for (name, from, to) in arith::REFUSED {
        v.push((
            name,
            "claims more than the rule gives",
            mutate(&arith::ann(name), from, to),
            false,
        ));
    }
    // dead types (unit U11): the paths the entry constraint rules out, and the same with a
    // constraint that does not
    v.push((
        "check_lock_nonzero",
        "accepted",
        fixture("check_lock_nonzero"),
        true,
    ));
    for name in noreturn::NAMES {
        v.push((name, "dead path", noreturn::ann(name), true));
    }
    // stops (unit U20b): a live call to `__assert_func` or `abort` ends its path, and the module
    // states `MeetsStop` with the record's stops
    for name in [
        "rtc_clk_xtal_freq_get",
        "mmu_hal_pages_to_bytes",
        "pcTaskGetName",
        "xTaskGetIdleTaskHandleForCore",
        "prvDeleteTCB.part.0",
    ] {
        v.push((name, "accepted", fixture(name), true));
    }
    let lock = fixture("check_lock_nonzero");
    v.push((
        "check_lock_nonzero",
        "a stop on a live path",
        mutate(
            &mutate(&lock, "where  0 < p ∧ p < 2^32", "where  p ≠ 0"),
            "stack  0",
            "stack  16",
        ),
        true,
    ));
    v.push((
        "rtc_clk_xtal_freq_get",
        "the stop's frame not in `stack`",
        mutate(&fixture("rtc_clk_xtal_freq_get"), "stack  16", "stack  0"),
        false,
    ));
    // Rust refuses a function that never returns without `ensures false`; the module states only
    // that the Lean checker accepts the record
    v.push((
        "prvDeleteTCB.part.0",
        "no `ensures false`",
        mutate(&fixture("prvDeleteTCB.part.0"), "#:   ensures false\n", ""),
        false,
    ));
    for (name, from, to) in noreturn::REFUSED {
        v.push((
            name,
            "the path may be taken",
            mutate(&noreturn::ann(name), from, to),
            false,
        ));
    }
    // comparison branches (unit U13): the facts a path relies on, and the entry constraints under
    // which the comparison does not give them (out of the window, signed for unsigned, wrap-around)
    for name in cmp::NAMES {
        v.push((name, "comparison facts", cmp::ann(name), true));
    }
    for (name, to) in cmp::REFUSED {
        v.push((
            name,
            "the comparison gives no such fact",
            mutate(&cmp::ann(name), cmp::pre(name), to),
            false,
        ));
    }
    // loads from the peripheral window (unit U14b): two firmware leaves, the hand-written programs,
    // and the claims and loads the rule refuses (a bound with no mask, two reads claimed equal, an
    // address off by one condition, a read value used as an address)
    let minor = fixture("efuse_hal_get_minor_chip_version");
    v.push((
        "esp_hw_stack_guard_get_pc",
        "peripheral load",
        fixture("esp_hw_stack_guard_get_pc"),
        true,
    ));
    v.push((
        "efuse_hal_get_minor_chip_version",
        "peripheral load",
        minor.clone(),
        true,
    ));
    v.push((
        "efuse_hal_get_minor_chip_version",
        "claims more than the mask gives",
        mutate(&minor, "r < 16", "r < 8"),
        false,
    ));
    for name in io::NAMES {
        v.push((name, "peripheral load", io::ann(name), true));
    }
    for (name, from, to, _, _) in io::REFUSED {
        v.push((
            name,
            "the read gives no such fact",
            mutate(&io::ann(name), from, to),
            false,
        ));
    }
    for (name, _) in io::REFUSED_CODE {
        v.push((name, "not a word of the window", io::ann(name), false));
    }
    // U19b: CSR reads
    for name in csr::NAMES {
        v.push((name, "CSR read", csr::ann(name), true));
    }
    for (name, from, to, _, _) in csr::REFUSED {
        v.push((
            name,
            "the read gives no such fact",
            mutate(&csr::ann(name), from, to),
            false,
        ));
    }
    for (name, _, _) in csr::REFUSED_CODE {
        v.push((
            name,
            "a CSR instruction the rules lack",
            csr::ann(name),
            false,
        ));
    }
    // U16: backward edges into a tail, and a cycle without a loop
    for name in backtail::NAMES {
        v.push((name, "backward edge into a tail", backtail::ann(name), true));
    }
    for name in backtail::REFUSED {
        v.push((
            name,
            "a cycle with no loop head",
            backtail::ann(name),
            false,
        ));
    }
    v.push((
        "s_update_cache_state",
        "accepted",
        fixture("s_update_cache_state"),
        true,
    ));
    // U14c: stores to the peripheral window
    for name in [
        "spi_flash_encryption_hal_disable",
        "esp_reset_reason_set_hint",
    ] {
        v.push((name, "peripheral store", fixture(name), true));
    }
    for name in io::STORE_NAMES {
        v.push((name, "peripheral store", io::ann(name), true));
    }
    for (name, from, to) in io::STORE_MODEM {
        v.push((
            name,
            "a modem clock register",
            mutate(&io::ann(name), from, to),
            true,
        ));
    }
    for (name, from, to) in io::STORE_OPENED {
        v.push((
            name,
            "a word unit U21a opened",
            mutate(&io::ann(name), from, to),
            true,
        ));
    }
    for (name, from, to, _) in io::STORE_REFUSED {
        v.push((
            name,
            "the range may reach a denied block",
            mutate(&io::ann(name), from, to),
            false,
        ));
    }
    for (name, _) in io::STORE_REFUSED_CODE {
        v.push((
            name,
            "not a word of the window a store may write",
            io::ann(name),
            false,
        ));
    }
    // U18b: word fields of borrowed ranges, the same at every point; a `lw` at one gets its value,
    // which addresses the peripheral window. The witness writes the field words (nonzero here, so
    // `Wit.words` is what makes them hold)
    let pmu_name = "pmu_hal_hp_set_sleep_active_backup_enable";
    let pmu = fixture(pmu_name);
    let spi = fixture("spi_flash_hal_check_status");
    let pmu_field = "{0: int(0x600B0000)}";
    v.extend([
        (pmu_name, "word field", pmu.clone(), true),
        (
            "spi_flash_hal_check_status",
            "word field",
            spi.clone(),
            true,
        ),
        (
            "spi_flash_hal_check_status",
            "two word fields 4 bytes apart",
            mutate(
                &spi,
                "ro {4: int(0x60003000)}",
                "ro {0: int(7), 4: int(0x60003000)}",
            ),
            true,
        ),
        (
            "vListInitialiseItem",
            "word field the store misses",
            mutate(&item, "bytes[20] rw", &format!("bytes[20] rw {pmu_field}")),
            true,
        ),
        (
            "vListInitialiseItem",
            "exit fields the entry ones",
            mutate(
                &item,
                "bytes[20] rw",
                &format!("bytes[20] rw {pmu_field} -> {pmu_field}"),
            ),
            true,
        ),
        (
            pmu_name,
            "word field apart from a global",
            mutate(
                &mutate(&pmu, "4 ∣ p", "4 ∣ p ∧ 1082167336 ≤ p"),
                "#:   stack  0",
                "#:   global xTickCount ro\n#:   stack  0",
            ),
            true,
        ),
        (
            "vListInitialiseItem",
            "store into a word field",
            mutate(&item, "bytes[20] rw", "bytes[20] rw {16: int(0)}"),
            false,
        ),
        (
            pmu_name,
            "word field removed",
            mutate(&pmu, &format!(" {pmu_field}"), ""),
            false,
        ),
        (
            pmu_name,
            "word field into a denied block",
            mutate(&pmu, &format!("ro {pmu_field}"), "ro {0: int(0x600B1C00)}"),
            false,
        ),
        (
            pmu_name,
            "word field that may meet a global",
            mutate(
                &pmu,
                "#:   stack  0",
                "#:   global xTickCount ro\n#:   stack  0",
            ),
            false,
        ),
    ]);
    v
}

/// The record of the function: from the hand-written parcels (`frames`) or from the ELF.
fn record(elf: &[u8], name: &str, ann: &str) -> Result<nocompiler_typed::rv32::Checked, String> {
    match frames::code(name)
        .or_else(|| arith::code(name))
        .or_else(|| noreturn::code(name))
        .or_else(|| cmp::code(name))
        .or_else(|| io::code(name))
        .or_else(|| backtail::code(name))
        .or_else(|| csr::code(name))
    {
        Some(code) => check_code(code, name, ann),
        None => check_function(elf, name, ann),
    }
    .map_err(|e| format!("{e:?}"))
}

/// One message of Lean's output: the line it is about and its text (up to the next message).
fn messages(output: &str) -> Vec<(usize, String)> {
    let mut out: Vec<(usize, String)> = Vec::new();
    for l in output.lines() {
        let header = l.split_once(": ").and_then(|(location, msg)| {
            if !["error", "warning", "info"]
                .iter()
                .any(|k| msg.trim_start().starts_with(k))
            {
                return None;
            }
            let mut parts = location.rsplitn(3, ':');
            parts.next()?.parse::<usize>().ok()?;
            let line = parts.next()?.parse::<usize>().ok()?;
            parts.next().map(|_| line)
        });
        match (header, out.last_mut()) {
            (Some(n), _) => out.push((n, l.to_string())),
            (None, Some(last)) => {
                last.1.push('\n');
                last.1.push_str(l);
            }
            (None, None) => {}
        }
    }
    out
}

#[test]
fn diagnostics_keep_line_numbers_across_drive_letters() {
    let first = r"C:\proofs\Batch.lean:17:4: error: failed";
    let second = "/tmp/Batch.lean:23:0: warning: unused";
    assert_eq!(
        messages(&format!("{first}\n  goal: False\n{second}")),
        vec![(17, format!("{first}\n  goal: False")), (23, second.into())]
    );
}

/// Several generated modules in one Lean file (each in its own namespace, so one `import` and one
/// process; loading `NoCompiler.RV32.Sound.Main` is most of the time of a module). Returns Lean's
/// run and, for each module, the lines of the file it occupies.
fn lean_batch(
    lake: &str,
    dir: &Path,
    name: &str,
    mods: &[String],
) -> (LeanRun, Vec<std::ops::Range<usize>>) {
    let header = "import NoCompiler.RV32.Sound.Main\n";
    let mut text = String::from(header);
    let mut ranges = Vec::new();
    for m in mods {
        let body = m
            .strip_prefix(header)
            .expect("a generated module starts with the import");
        let start = text.lines().count() + 1;
        text.push_str(body);
        ranges.push(start..text.lines().count() + 1);
    }
    let file = dir.join(format!("{name}.lean"));
    std::fs::write(&file, &text).unwrap();
    (lean_check(lake, &file), ranges)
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
    // every record is checked by Rust here and written as a module; Lean then runs all the modules
    // in one process (`lean_batch`)
    struct Case {
        label: String,
        rust: bool,
        text: String,
        /// For the plain accepted record of each function: the module with a witness Lean must
        /// refuse (a misaligned sp).
        skewed: Option<String>,
    }
    let mut cs: Vec<Case> = Vec::new();
    for (i, (name, label, ann, want)) in cases().into_iter().enumerate() {
        let checked =
            record(&elf, name, &ann).unwrap_or_else(|e| panic!("{name} ({label}): no record: {e}"));
        let rust = checked.outcome.accepted();
        assert_eq!(
            rust, want,
            "{name} ({label}): Rust said {rust}, expected {want}"
        );
        let module = format!("Agree{i}");
        let wit = rust.then(|| {
            witness::find(&checked.record, &checked.code)
                .unwrap_or_else(|e| panic!("{name} ({label}): no witness: {e}"))
        });
        let text = lean::module(
            &checked.record,
            &checked.code,
            &checked.outcome,
            wit.as_ref(),
            &module,
        );
        // a witness Lean refuses is not a proof of `pre_sat`
        let skewed = wit.as_ref().filter(|_| label == "accepted").map(|w| {
            let sp = format!("sp := 0x{:08x}#32", w.sp);
            assert!(text.contains(&sp), "{name} ({label})");
            text.replacen(&sp, &format!("sp := 0x{:08x}#32", w.sp | 1), 1)
                .replacen(&module, &format!("Skewed{i}"), usize::MAX)
        });
        cs.push(Case {
            label: format!("{name} ({label})"),
            rust,
            text,
            skewed,
        });
    }
    let std = "depends on axioms: [propext, Classical.choice, Quot.sound]";
    let mut failures = Vec::new();
    let (run, ranges) = lean_batch(
        &lake,
        dir.path(),
        "Agree",
        &cs.iter().map(|c| c.text.clone()).collect::<Vec<_>>(),
    );
    let msgs = messages(&run.output);
    for (i, c) in cs.iter().enumerate() {
        let module = format!("Agree{i}");
        let errors: Vec<&str> = msgs
            .iter()
            .filter(|(n, m)| ranges[i].contains(n) && m.contains(": error"))
            .map(|(_, m)| m.as_str())
            .collect();
        let axioms_ok = ["meets", "pre_sat", "proved"]
            .iter()
            .all(|t| run.output.contains(&format!("{module}.{t}' {std}")));
        let agrees = errors.is_empty() && (axioms_ok == c.rust);
        eprintln!(
            "{} : rust {}, lean {}",
            c.label,
            if c.rust { "checked" } else { "rejected" },
            if agrees { "agrees" } else { "DISAGREES" }
        );
        if !agrees {
            failures.push(format!(
                "{}: rust {}; lean axioms={axioms_ok}; errors:\n{}",
                c.label,
                c.rust,
                errors
                    .join("\n")
                    .lines()
                    .take(30)
                    .collect::<Vec<_>>()
                    .join("\n")
            ));
        }
    }
    let accepted = cs.iter().filter(|c| c.rust).count();
    let rejected = cs.len() - accepted;
    // modules that Lean must refuse at `pre_sat` (`fn.satOk code wit = true`): the skewed
    // witnesses; a read-write range over the function's own code, or two read-write ranges that
    // meet (the precondition can hold, the record is accepted, and the forged witness breaks
    // `Protected` or `Separated`); and an unsatisfiable precondition (the entry constraint is
    // false under every valuation) with a forged witness
    let mut refused: Vec<(String, String)> = Vec::new();
    for c in &cs {
        if let Some(t) = &c.skewed {
            refused.push((format!("{} with a misaligned sp", c.label), t.clone()));
        }
    }
    let (item, list) = (fixture("vListInitialiseItem"), fixture("vListInitialise"));
    let forge =
        |name: &str, text: &str, vals: Vec<(u32, i128)>, words: Vec<(u32, u32)>, module: &str| {
            let checked = check_function(&elf, name, text).unwrap();
            assert!(checked.outcome.accepted(), "{module}");
            let forged = witness::Witness {
                vals,
                sp: 0x4082_0000,
                ra: checked
                    .code
                    .base
                    .wrapping_add(2 * checked.record.size as u32),
                words,
            };
            lean::module(
                &checked.record,
                &checked.code,
                &checked.outcome,
                Some(&forged),
                module,
            )
        };
    // `ra` is the end of the code: outside it, as `satOk` wants
    refused.push((
        "a read-write range over the code".into(),
        forge(
            "vListInitialise",
            &list,
            vec![(0, 0x4200_b278)],
            vec![],
            "Forged1",
        ),
    ));
    refused.push((
        "two read-write ranges that meet".into(),
        forge(
            "vListInitialiseItem",
            &two_borrows(&item),
            vec![(0, 0), (1, 16)],
            vec![],
            "Forged2",
        ),
    ));
    // (unit U18b) a field the witness's memory does not hold (no word written: the bytes are 0),
    // and a range with fields over the function's code (its field holds in the witness's memory)
    let pmu_name = "pmu_hal_hp_set_sleep_active_backup_enable";
    let pmu = fixture(pmu_name);
    refused.push((
        "a field its memory does not hold".into(),
        forge(pmu_name, &pmu, vec![(0, 0)], vec![], "Forged3"),
    ));
    refused.push((
        "a range with fields over the code".into(),
        forge(
            pmu_name,
            &pmu,
            vec![(0, 0x4080_2dc0)],
            vec![(0x4080_2dc0, 0x600b_0000)],
            "Forged4",
        ),
    ));
    let contradiction = fixture("nc_sum_contradiction");
    let checked = check_function(&elf, "nc_sum", &contradiction).unwrap();
    assert!(checked.outcome.accepted());
    assert!(witness::find(&checked.record, &checked.code).is_err());
    let forged = witness::Witness {
        vals: vec![(0, 0), (1, 0)],
        sp: 0x4082_0000,
        ra: checked
            .code
            .base
            .wrapping_add(2 * checked.record.size as u32),
        words: vec![],
    };
    refused.push((
        "`0 < 0` with a forged witness".into(),
        lean::module(
            &checked.record,
            &checked.code,
            &checked.outcome,
            Some(&forged),
            "Contradiction",
        ),
    ));
    let (run, ranges) = lean_batch(
        &lake,
        dir.path(),
        "Refused",
        &refused.iter().map(|r| r.1.clone()).collect::<Vec<_>>(),
    );
    let msgs = messages(&run.output);
    for (i, (what, _)) in refused.iter().enumerate() {
        let refusing = msgs.iter().any(|(n, m)| {
            ranges[i].contains(n) && m.contains(": error") && m.contains("fn.satOk code wit = true")
        });
        eprintln!(
            "{what}: lean {}",
            if refusing { "refuses" } else { "ACCEPTS" }
        );
        if !refusing {
            failures.push(format!(
                "Lean accepted pre_sat with {what}:\n{}",
                run.output.lines().take(20).collect::<Vec<_>>().join("\n")
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "Lean and Rust differ:\n{}",
        failures.join("\n\n")
    );
    // not vacuous: the functions and the variants were all run
    // (check_lock_nonzero and the dead-path programs of U11 included)
    assert_eq!(
        accepted,
        13 + arith::NAMES.len()
            + 1
            + noreturn::NAMES.len()
            + cmp::NAMES.len()
            + 2
            + io::NAMES.len()
            + 2
            + io::STORE_NAMES.len()
            + io::STORE_MODEM.len()
            + io::STORE_OPENED.len()
            + backtail::NAMES.len()
            + 1
            + 6 // unit U18b: word fields
            + csr::NAMES.len()
            + 6 // unit U20b: stops
    );
    assert!(
        rejected
            >= 28
                + arith::REFUSED.len()
                + noreturn::REFUSED.len()
                + cmp::REFUSED.len()
                + 1
                + io::REFUSED.len()
                + io::REFUSED_CODE.len()
                + io::STORE_REFUSED.len()
                + io::STORE_REFUSED_CODE.len()
                + backtail::REFUSED.len()
                + 3 // gp_restore, gp_load, gp_auipc (unit U15c; gp_write is in the 28)
                + 4 // unit U18b: a store into a field, no field, a denied block, a global
                + csr::REFUSED.len()
                + csr::REFUSED_CODE.len()
                + 2, // unit U20b: a stop's frame, no `ensures false`
        "{rejected}"
    );
}

/// The deny list of the Rust checker (`check::io_deny`, the denied blocks of `check::IO_BLOCKS`) is the table the theorem states (`ioDeny` of
/// `lean/NoCompiler/RV32/Step.lean`): Lean decides the equality, by `rfl`.
#[test]
fn lean_io_deny_is_the_rust_table() {
    let Some(lake) = common::lake_or_skip("lean_io_deny_is_the_rust_table") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Step\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_io_deny_is_the_rust_table",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let blocks: Vec<String> = nocompiler_typed::rv32::check::io_deny()
        .map(|(_, b, n)| format!("⟨{b:#x}, {n:#x}⟩"))
        .collect();
    let file = dir.path().join("deny.lean");
    std::fs::write(
        &file,
        format!(
            "import NoCompiler.RV32.Step\n\nexample : NoCompiler.RV32.ioDeny = [{}] := rfl\n",
            blocks.join(", ")
        ),
    )
    .unwrap();
    let run = lean_check(&lake, &file);
    assert!(run.ok, "Lean's ioDeny is not io_deny():\n{}", run.output);
}

/// The CSR tables of the Rust checker (`check::CSR_READ`, `check::CSR_WRITE`) are the ones the
/// theorem states (`csrRead`, `csrWrite` of `lean/NoCompiler/RV32/Step.lean`, unit U19a): Lean
/// decides the equality, by `rfl`.
#[test]
fn lean_csr_tables_are_the_rust_tables() {
    let Some(lake) = common::lake_or_skip("lean_csr_tables_are_the_rust_tables") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Step\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_csr_tables_are_the_rust_tables",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let list = |t: &[u32]| {
        t.iter()
            .map(|c| format!("{c:#x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let file = dir.path().join("csr.lean");
    std::fs::write(
        &file,
        format!(
            "import NoCompiler.RV32.Step\n\nexample : NoCompiler.RV32.csrRead = [{}] := rfl\nexample : NoCompiler.RV32.csrWrite = [{}] := rfl\n",
            list(&nocompiler_typed::rv32::check::CSR_READ),
            list(&nocompiler_typed::rv32::check::CSR_WRITE)
        ),
    )
    .unwrap();
    let run = lean_check(&lake, &file);
    assert!(run.ok, "Lean's CSR tables are not Rust's:\n{}", run.output);
}

/// A closed set of functions (U9b): `realtime_getres` and the IRAM function it calls. Lean decides
/// `Prog.ok` on the set's image, the segments are disjoint, and `proved` has the standard axioms
/// only. Three modules must fail: a witness with a misaligned sp, an image whose segments overlap
/// (`Code.Disjoint` is false), and a table whose callee's region is not the callee's (`Prog.ok`
/// is false). The same file has the module of `realtime_getres` with the callee assumed (U9c):
/// accepted, its `proved` has the hypothesis and the standard axioms; and two that must fail, a
/// table whose assumed region is not the callee's (`Prog.okA` is false) and the closed-set theorem
/// `Prog.ok` stated for a function whose callee is not in the list.
#[test]
fn lean_decides_a_closed_set() {
    let Some(lake) = common::lake_or_skip("lean_decides_a_closed_set") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_decides_a_closed_set",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let elf = std::fs::read(common::root().join("tests/rv32/fixtures/esp32c61.elf")).unwrap();
    let names = ["realtime_getres", "esp_system_get_time_resolution"];
    let anns: Vec<String> = names.iter().map(|n| fixture(n)).collect();
    let pairs: Vec<(&str, &str)> = names
        .iter()
        .copied()
        .zip(anns.iter().map(String::as_str))
        .collect();
    let set = nocompiler_typed::rv32::check_set(&elf, &pairs).unwrap();
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    let ws: Vec<witness::Witness> = set
        .members
        .iter()
        .map(|m| witness::find_in(&m.record, &set.image).unwrap())
        .collect();
    let parts = || -> Vec<lean::Member> {
        set.members
            .iter()
            .zip(&ws)
            .map(|(m, w)| lean::Member {
                f: &m.record,
                witness: w,
            })
            .collect()
    };
    let ok = lean::set_module(&parts(), &[], &set.image, "SetOk");
    assert_eq!(
        lean::audit_set(&ok, &[vec![], vec![]], &[false; 2], &[]),
        Ok(())
    );
    // 1. a misaligned sp in the first function's witness
    let sp = format!("sp := 0x{:08x}#32", ws[0].sp);
    assert!(ok.contains(&sp));
    let skewed = ok
        .replacen(&sp, &format!("sp := 0x{:08x}#32", ws[0].sp | 1), 1)
        .replace("SetOk", "SetSkewed");
    // 2. an image with a segment twice: two segments that overlap
    let mut doubled = set.image.clone();
    doubled.segs.push(doubled.segs[0].clone());
    let overlap = lean::set_module(&parts(), &[], &doubled, "SetOverlap");
    // 3. a callee table that gives the callee a region that is not its own
    let wrong = ok
        .replacen("[(0x408002c4#32, 6)]", "[(0x408002c4#32, 4)]", 1)
        .replace("SetOk", "SetWrongDom");
    assert_ne!(wrong, ok);
    // 4. the caller alone, its callee assumed
    let rt = fixture("realtime_getres");
    let callee = fixture("esp_system_get_time_resolution");
    let aset = nocompiler_typed::rv32::check_set_assuming(
        &elf,
        &[("realtime_getres", rt.as_str())],
        &[("esp_system_get_time_resolution", callee.as_str())],
    )
    .unwrap();
    assert!(aset.members[0].outcome.accepted());
    let aw = witness::find_in(&aset.members[0].record, &aset.image).unwrap();
    let aparts = [lean::Member {
        f: &aset.members[0].record,
        witness: &aw,
    }];
    let assuming = lean::set_module(&aparts, &aset.assumed, &aset.image, "SetAssuming");
    assert_eq!(
        lean::audit_set(&assuming, &[vec![]], &[false; 1], &aset.assumed),
        Ok(())
    );
    // 5. the assumed region is not the callee's
    let wrong_assumed = assuming
        .replacen("[(0x408002c4#32, 6)]", "[(0x408002c4#32, 4)]", 1)
        .replace("SetAssuming", "SetAssumedWrongDom");
    assert_ne!(wrong_assumed, assuming);
    // 6. the closed-set `chk` for a function whose callee is not in the list
    let no_assumed = assuming
        .replace("Prog.okA code assumed prog", "Prog.ok code prog")
        .replace("SetAssuming", "SetNoAssumed");
    // 7. (unit U20b) a set whose caller may stop (`__assert_func`) and whose tail callee returns:
    // `MeetsStop` with `stops_0`, `Meets` for the callee
    let snames = ["vPortExitCritical", "vPortClearInterruptMaskFromISR"];
    let sanns: Vec<String> = snames.iter().map(|n| fixture(n)).collect();
    let spairs: Vec<(&str, &str)> = snames
        .iter()
        .copied()
        .zip(sanns.iter().map(String::as_str))
        .collect();
    let sset = nocompiler_typed::rv32::check_set(&elf, &spairs).unwrap();
    assert!(sset.members.iter().all(|m| m.outcome.accepted()));
    let sws: Vec<witness::Witness> = sset
        .members
        .iter()
        .map(|m| witness::find_in(&m.record, &sset.image).unwrap())
        .collect();
    let sparts: Vec<lean::Member> = sset
        .members
        .iter()
        .zip(&sws)
        .map(|(m, w)| lean::Member {
            f: &m.record,
            witness: w,
        })
        .collect();
    let stops = lean::set_module(&sparts, &[], &sset.image, "SetStops");
    let sstops: Vec<Vec<u32>> = sset.members.iter().map(|m| m.record.stop_addrs()).collect();
    assert_eq!(sstops, vec![vec![0x4080_4036], vec![]]);
    assert_eq!(lean::audit_set(&stops, &sstops, &[false; 2], &[]), Ok(()));
    assert!(stops.contains("Prog.soundStop code T prog chk fn_0"));
    assert!(stops.contains("Prog.sound code T prog chk fn_1"));
    // the audit wants exactly the record's stops
    assert!(lean::audit_set(&stops, &[vec![0x4080_3fc0], vec![]], &[false; 2], &[]).is_err());
    assert!(lean::audit_set(&stops, &[vec![], vec![]], &[false; 2], &[]).is_err());
    // 8. the stop list names `abort`, which the caller does not call: `Fn.check` refuses
    let wrong_stop = stops
        .replacen(
            "def stops_0 : List NoCompiler.RV32.Word := [0x40804036#32]",
            "def stops_0 : List NoCompiler.RV32.Word := [0x40803fc0#32]",
            1,
        )
        .replace("SetStops", "SetWrongStop");
    assert_ne!(wrong_stop, stops);
    // 9. (unit U20c) a closed set whose caller tail-calls a callee that may stop: both list it
    let cnames = [
        "periph_rcc_exit",
        "vPortExitCritical",
        "vPortClearInterruptMaskFromISR",
    ];
    let canns: Vec<String> = cnames.iter().map(|n| fixture(n)).collect();
    let cpairs: Vec<(&str, &str)> = cnames
        .iter()
        .copied()
        .zip(canns.iter().map(String::as_str))
        .collect();
    let cset = nocompiler_typed::rv32::check_set(&elf, &cpairs).unwrap();
    assert!(cset.members.iter().all(|m| m.outcome.accepted()));
    let cws: Vec<witness::Witness> = cset
        .members
        .iter()
        .map(|m| witness::find_in(&m.record, &cset.image).unwrap())
        .collect();
    let cparts: Vec<lean::Member> = cset
        .members
        .iter()
        .zip(&cws)
        .map(|(m, w)| lean::Member {
            f: &m.record,
            witness: w,
        })
        .collect();
    let inherit = lean::set_module(&cparts, &[], &cset.image, "SetInherit");
    let cstops: Vec<Vec<u32>> = cset.members.iter().map(|m| m.record.stop_addrs()).collect();
    assert_eq!(cstops, vec![vec![0x4080_4036], vec![0x4080_4036], vec![]]);
    assert_eq!(
        lean::audit_set(&inherit, &cstops, &vec![false; cstops.len()], &[]),
        Ok(())
    );
    // 10. the caller's list without the callee's stop: `Prog.ok` refuses
    let missing = inherit
        .replacen(
            "def stops_0 : List NoCompiler.RV32.Word := [0x40804036#32]",
            "def stops_0 : List NoCompiler.RV32.Word := []",
            1,
        )
        .replace("SetInherit", "SetMissing");
    assert_ne!(missing, inherit);
    // 11. (unit U20c) an assumed callee that may stop: the hypothesis is `MeetsStop` with its stops
    let xset = nocompiler_typed::rv32::check_set_assuming(
        &elf,
        &[("esp_clk_xtal_freq", fixture("esp_clk_xtal_freq").as_str())],
        &[(
            "rtc_clk_xtal_freq_get",
            fixture("rtc_clk_xtal_freq_get").as_str(),
        )],
    )
    .unwrap();
    assert!(xset.members[0].outcome.accepted());
    let xw = witness::find_in(&xset.members[0].record, &xset.image).unwrap();
    let xparts = [lean::Member {
        f: &xset.members[0].record,
        witness: &xw,
    }];
    let assume_stop = lean::set_module(&xparts, &xset.assumed, &xset.image, "SetAssumeStop");
    assert_eq!(
        lean::audit_set(
            &assume_stop,
            &[vec![0x4080_4036]],
            &[false; 1],
            &xset.assumed
        ),
        Ok(())
    );
    assert!(assume_stop.contains(lean::ASSUME_STOP_HYP));
    // 12. the caller's list names `abort`, not the assumed callee's `__assert_func`
    let assume_miss = assume_stop
        .replacen(
            "def stops_0 : List NoCompiler.RV32.Word := [0x40804036#32]",
            "def stops_0 : List NoCompiler.RV32.Word := [0x40803fc0#32]",
            1,
        )
        .replace("SetAssumeStop", "SetAssumeMiss");
    assert_ne!(assume_miss, assume_stop);
    let mut text = String::from(
        "import NoCompiler.RV32.Sound.Prog\nimport NoCompiler.RV32.Sound.Sat\nimport NoCompiler.RV32.Image\n",
    );
    let mut ranges = Vec::new();
    for m in [
        &ok,
        &skewed,
        &overlap,
        &wrong,
        &assuming,
        &wrong_assumed,
        &no_assumed,
        &stops,
        &wrong_stop,
        &inherit,
        &missing,
        &assume_stop,
        &assume_miss,
    ] {
        let body: String = m
            .lines()
            .filter(|l| !l.starts_with("import "))
            .map(|l| format!("{l}\n"))
            .collect();
        let start = text.lines().count() + 1;
        text.push_str(&body);
        ranges.push(start..text.lines().count() + 1);
    }
    let file = dir.path().join("Set.lean");
    std::fs::write(&file, &text).unwrap();
    let run = lean_check(&lake, &file);
    let msgs = messages(&run.output);
    let errors = |i: usize| -> Vec<&str> {
        msgs.iter()
            .filter(|(n, m)| ranges[i].contains(n) && m.contains(": error"))
            .map(|(_, m)| m.as_str())
            .collect()
    };
    assert!(errors(0).is_empty(), "the accepted set: {:?}", errors(0));
    assert!(
        run.output
            .contains("'SetOk.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"),
        "{}",
        run.output
    );
    assert!(
        errors(1).iter().any(|m| m.contains("satOkIn")),
        "a misaligned sp: {:?}",
        errors(1)
    );
    assert!(
        errors(2).iter().any(|m| m.contains("code.Disjoint = true")),
        "overlapping segments: {:?}",
        errors(2)
    );
    assert!(
        errors(3)
            .iter()
            .any(|m| m.contains("Prog.ok code prog = true")),
        "a wrong region in the table: {:?}",
        errors(3)
    );
    assert!(
        errors(4).is_empty(),
        "the set with an assumed callee: {:?}",
        errors(4)
    );
    assert!(
        run.output.contains(
            "'SetAssuming.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
        ),
        "{}",
        run.output
    );
    assert!(
        errors(5)
            .iter()
            .any(|m| m.contains("Prog.okA code assumed prog = true")),
        "a wrong assumed region: {:?}",
        errors(5)
    );
    assert!(
        errors(6)
            .iter()
            .any(|m| m.contains("Prog.ok code prog = true")),
        "an assumed callee taken for a proved one: {:?}",
        errors(6)
    );
    assert!(errors(7).is_empty(), "the set with a stop: {:?}", errors(7));
    assert!(
        run.output.contains(
            "'SetStops.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
        ),
        "{}",
        run.output
    );
    assert!(
        errors(8)
            .iter()
            .any(|m| m.contains("Prog.ok code prog = true")),
        "a stop the caller does not call: {:?}",
        errors(8)
    );
    assert!(
        errors(9).is_empty(),
        "the set whose callee may stop: {:?}",
        errors(9)
    );
    assert!(
        run.output.contains(
            "'SetInherit.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
        ),
        "{}",
        run.output
    );
    assert!(
        errors(10)
            .iter()
            .any(|m| m.contains("Prog.ok code prog = true")),
        "a caller's list without its callee's stop: {:?}",
        errors(10)
    );
    assert!(
        errors(11).is_empty(),
        "the set whose assumed callee may stop: {:?}",
        errors(11)
    );
    assert!(
        run.output.contains(
            "'SetAssumeStop.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
        ),
        "{}",
        run.output
    );
    assert!(
        errors(12)
            .iter()
            .any(|m| m.contains("Prog.okAS code assumed prog = true")),
        "a caller's list without its assumed callee's stop: {:?}",
        errors(12)
    );
}

/// Tail calls (unit U12): the closed sets with tail calls that Rust accepts are proved by Lean, and
/// the variants Rust refuses (an exit the callee does not give, a callee needing more stack, a jump
/// before the frame is torn down or ra restored, a jump through a register of unknown value) are
/// refused by Lean's `Prog.ok` too. One Lean file.
#[test]
fn lean_decides_tail_calls() {
    use nocompiler_typed::rv32::{SetChecked, ann, check_set, infer};
    let Some(lake) = common::lake_or_skip("lean_decides_tail_calls") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_decides_tail_calls",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let elf = std::fs::read(common::root().join("tests/rv32/fixtures/esp32c61.elf")).unwrap();
    let set_of = |names: &[&str], edit: &dyn Fn(usize, String) -> String| -> SetChecked {
        let anns: Vec<String> = names
            .iter()
            .enumerate()
            .map(|(i, n)| edit(i, fixture(n)))
            .collect();
        let pairs: Vec<(&str, &str)> = names
            .iter()
            .copied()
            .zip(anns.iter().map(String::as_str))
            .collect();
        check_set(&elf, &pairs).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    let module = |set: &SetChecked, id: &str| -> String {
        let ws: Vec<witness::Witness> = set
            .members
            .iter()
            .map(|m| witness::find_in(&m.record, &set.image).unwrap())
            .collect();
        let parts: Vec<lean::Member> = set
            .members
            .iter()
            .zip(&ws)
            .map(|(m, w)| lean::Member {
                f: &m.record,
                witness: w,
            })
            .collect();
        lean::set_module(&parts, &[], &set.image, id)
    };
    let keep = |_: usize, t: String| t;
    let xport = [
        "xPortCheckValidTCBMem",
        "xPortCheckValidListMem",
        "esp_ptr_byte_accessible",
    ];
    let flash = [
        "flash_init_state",
        "spi_flash_init_chip_state",
        "mspi_timing_flash_tuning",
    ];
    // (module, Rust accepted every member)
    let mut mods: Vec<(String, bool)> = Vec::new();
    for (i, names) in [
        &["esp_efuse_check_errors", "esp_efuse_utility_check_errors"][..],
        &xport[..],
        &flash[..],
    ]
    .iter()
    .enumerate()
    {
        let set = set_of(names, &keep);
        assert!(
            set.members.iter().all(|m| m.outcome.accepted()),
            "{names:?}"
        );
        mods.push((module(&set, &format!("TailOk{i}")), true));
    }
    // the exit: the caller claims 0, the callee gives 0 or 1
    let set = set_of(&xport, &|i, t| {
        if i == 0 {
            mutate(&t, "where 0 ≤ r ≤ 1", "where r = 0")
        } else {
            t
        }
    });
    assert!(!set.members[0].outcome.accepted());
    mods.push((module(&set, "TailExit"), false));
    // the callee needs 16 bytes of stack, the caller has none
    let set = set_of(&xport, &|i, t| {
        if i == 1 {
            mutate(&t, "#:   stack 0", "#:   stack 16")
        } else {
            t
        }
    });
    assert!(!set.members[0].outcome.accepted());
    mods.push((module(&set, "TailStack"), false));
    // flash_init_state's parcels patched: `c.nop` for `addi sp, sp, 16` (the frame is still there),
    // `c.nop` for `lw ra, 12(sp)` (ra is not restored), `jalr x0, 0(a1)` for the `jal x0`
    for (id, at, patch) in [
        ("TailFrame", 4, &[0x0001u16][..]),
        ("TailRa", 3, &[0x0001][..]),
        ("TailReg", 5, &[0x8067, 0x0005][..]),
    ] {
        let mut set = set_of(&flash, &keep);
        set.image.segs[0].halves[at..at + patch.len()].copy_from_slice(patch);
        let code = set.image.segs[0].clone();
        let m = &mut set.members[0];
        assert_eq!(m.record.name, "flash_init_state");
        let a = ann::parse(&fixture("flash_init_state"), "flash_init_state").unwrap();
        let record = infer::build_in(
            &code,
            "flash_init_state",
            &a,
            m.record.callees.clone(),
            Default::default(),
        )
        .unwrap();
        m.outcome = record.check(&code);
        assert!(!m.outcome.accepted(), "{id}");
        m.record = record;
        m.code = code;
        mods.push((module(&set, id), false));
    }
    let mut text = String::from(
        "import NoCompiler.RV32.Sound.Prog\nimport NoCompiler.RV32.Sound.Sat\nimport NoCompiler.RV32.Image\n",
    );
    let mut ranges = Vec::new();
    for (m, _) in &mods {
        let body: String = m
            .lines()
            .filter(|l| !l.starts_with("import "))
            .map(|l| format!("{l}\n"))
            .collect();
        let start = text.lines().count() + 1;
        text.push_str(&body);
        ranges.push(start..text.lines().count() + 1);
    }
    let file = dir.path().join("Tail.lean");
    std::fs::write(&file, &text).unwrap();
    let run = lean_check(&lake, &file);
    let msgs = messages(&run.output);
    for (i, (m, rust_ok)) in mods.iter().enumerate() {
        let id = m
            .lines()
            .find_map(|l| l.strip_prefix("namespace "))
            .unwrap()
            .to_string();
        let errors: Vec<&str> = msgs
            .iter()
            .filter(|(n, m)| ranges[i].contains(n) && m.contains(": error"))
            .map(|(_, m)| m.as_str())
            .collect();
        if *rust_ok {
            assert!(errors.is_empty(), "{id}: {errors:?}");
            assert!(
                run.output.contains(&format!(
                    "'{id}.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
                )),
                "{id}: {}",
                run.output
            );
        } else {
            assert!(
                errors
                    .iter()
                    .any(|m| m.contains("Prog.ok code prog = true")),
                "{id}: Rust refuses, Lean must too: {errors:?}"
            );
        }
    }
    assert_eq!(mods.iter().filter(|(_, ok)| !ok).count(), 5);
}

/// Callees that borrow global variables (unit U15b): the closed sets Rust accepts (a tail call to a
/// callee that writes a global, three tail calls deep to one that reads one, and an ordinary call
/// from inside a frame to a callee that names the caller's global) are proved by Lean, and the
/// callers Rust refuses (at a tail call: the callee's global not held, held read-only for a
/// read-write one, held only in part; at an ordinary call: held read-only for a read-write one, not
/// held; with the callee assumed: not held, and an assumed callee whose globals overlap while one is
/// read-write) are refused by Lean's `Prog.ok` / `Prog.okA` too. (Unit U15c) The same for gp: the
/// closed set of `MODEM_CLOCK_instance`, which says what gp holds and calls a callee that does too,
/// and a tail call between two functions that both say it, are proved; a caller that does not say
/// it (tail call, ordinary call, assumed callee), says another value, or a leaf whose wrong value
/// puts a load outside its object, is refused. One Lean file.
#[test]
fn lean_decides_callee_globals() {
    use nocompiler_typed::rv32::{SetChecked, check_set_assuming};
    let Some(lake) = common::lake_or_skip("lean_decides_callee_globals") else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe.lean");
    std::fs::write(&probe, "import NoCompiler.RV32.Sound.Prog\n").unwrap();
    let p = lean_check(&lake, &probe);
    if !p.ok {
        common::rv32_missing(
            "lean_decides_callee_globals",
            &format!(
                "the built Lean project (cd lean && lake build NoCompiler): {}",
                p.output.trim()
            ),
        );
        return;
    }
    let elf = std::fs::read(common::root().join("tests/rv32/fixtures/esp32c61.elf")).unwrap();
    // the functions with their `.ann` texts, and the assumed callees with theirs
    let set_of = |fns: &[(&str, String)], assumed: &[(&str, String)]| -> SetChecked {
        let pairs: Vec<(&str, &str)> = fns.iter().map(|(n, t)| (*n, t.as_str())).collect();
        let apairs: Vec<(&str, &str)> = assumed.iter().map(|(n, t)| (*n, t.as_str())).collect();
        check_set_assuming(&elf, &pairs, &apairs).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    let named = |names: &[&'static str]| -> Vec<(&'static str, String)> {
        names.iter().map(|n| (*n, fixture(n))).collect()
    };
    let module = |set: &SetChecked, id: &str| -> String {
        let ws: Vec<witness::Witness> = set
            .members
            .iter()
            .map(|m| witness::find_in(&m.record, &set.image).unwrap())
            .collect();
        let parts: Vec<lean::Member> = set
            .members
            .iter()
            .zip(&ws)
            .map(|(m, w)| lean::Member {
                f: &m.record,
                witness: w,
            })
            .collect();
        lean::set_module(&parts, &set.assumed, &set.image, id)
    };
    // (module, Rust accepted every member, the theorem Lean must refuse)
    let mut mods: Vec<(String, bool, &str)> = Vec::new();
    // an ordinary call (`jal ra`, from inside a frame whose slot holds ra): charge_pump_init holds
    // `pvt_pump_enable_flag` read-only, and the callee is given a line that names it
    let blk = fixture("efuse_hal_blk_version");
    let with_global = |g: &str| {
        mutate(
            &blk,
            "#: fn efuse_hal_blk_version []\n",
            &format!("#: fn efuse_hal_blk_version []\n#:   global {g}\n"),
        )
    };
    let pump = |g: &str| {
        vec![
            ("charge_pump_init", fixture("charge_pump_init")),
            ("efuse_hal_blk_version", with_global(g)),
        ]
    };
    let ok_sets = [
        named(&["spi_flash_op_lock", "vTaskSuspendAll"]),
        named(&["main_flash_op_status", "spi_flash_set_erasing_flag"]),
        named(&[
            "spi_flash_cache_enabled",
            "cache_hal_is_cache_enabled",
            "s_get_cache_state",
        ]),
        pump("pvt_pump_enable_flag ro"),
    ];
    for (i, fns) in ok_sets.iter().enumerate() {
        let set = set_of(fns, &[]);
        assert!(set.members.iter().all(|m| m.outcome.accepted()), "{i}");
        mods.push((module(&set, &format!("GlobOk{i}")), true, ""));
    }
    let lock = fixture("spi_flash_op_lock");
    let line = "#:   global uxSchedulerSuspended rw";
    let susp = || ("vTaskSuspendAll", fixture("vTaskSuspendAll"));
    for (id, fns) in [
        (
            "GlobNotHeld",
            vec![
                ("spi_flash_op_lock", mutate(&lock, &format!("{line}\n"), "")),
                susp(),
            ],
        ),
        (
            "GlobReadOnly",
            vec![
                (
                    "spi_flash_op_lock",
                    mutate(&lock, line, "#:   global uxSchedulerSuspended ro"),
                ),
                susp(),
            ],
        ),
        (
            "GlobPart",
            vec![
                (
                    "spi_flash_op_lock",
                    mutate(&lock, line, "#:   borrow 1082167296 ↦ bytes[2] rw"),
                ),
                susp(),
            ],
        ),
        ("GlobCallReadOnly", pump("pvt_pump_enable_flag rw")),
        ("GlobCallNotHeld", pump("xTickCount ro")),
    ] {
        let set = set_of(&fns, &[]);
        assert!(!set.members[0].outcome.accepted(), "{id}");
        mods.push((module(&set, id), false, "Prog.ok code prog = true"));
    }
    let overlap = "#: fn vTaskSuspendAll []\n#:   borrow 1082167296 ↦ bytes[4] rw\n#:   borrow 1082167298 ↦ bytes[4] ro\n#:   stack  0\n";
    for (id, caller, callee) in [
        (
            "GlobAssumedNotHeld",
            mutate(&lock, &format!("{line}\n"), ""),
            fixture("vTaskSuspendAll"),
        ),
        (
            "GlobAssumedOverlap",
            mutate(&lock, line, "#:   borrow 1082167296 ↦ bytes[8] rw"),
            overlap.to_string(),
        ),
    ] {
        let set = set_of(
            &[("spi_flash_op_lock", caller)],
            &[("vTaskSuspendAll", callee)],
        );
        assert!(!set.members[0].outcome.accepted(), "{id}");
        mods.push((module(&set, id), false, "Prog.okA code assumed prog = true"));
    }
    // (unit U15c) gp: callees given an `in gp` clause they do not need
    let gp = "#:   in     gp: int(__global_pointer$)\n";
    let with_gp = |name: &str| {
        let head = format!("#: fn {name} []\n");
        mutate(&fixture(name), &head, &format!("{head}{gp}"))
    };
    let lock_with = |v: &str| mutate(&with_gp("spi_flash_op_lock"), "__global_pointer$", v);
    for (id, fns) in [
        (
            "GpSet",
            named(&[
                "MODEM_CLOCK_instance",
                "modem_clock_device_context",
                "modem_clock_domain_icg_config",
            ]),
        ),
        (
            "GpTail",
            vec![
                ("spi_flash_op_lock", with_gp("spi_flash_op_lock")),
                ("vTaskSuspendAll", with_gp("vTaskSuspendAll")),
            ],
        ),
    ] {
        let set = set_of(&fns, &[]);
        assert!(set.members.iter().all(|m| m.outcome.accepted()), "{id}");
        mods.push((module(&set, id), true, ""));
    }
    for (id, fns) in [
        (
            "GpTailNotHeld",
            vec![
                ("spi_flash_op_lock", lock.clone()),
                ("vTaskSuspendAll", with_gp("vTaskSuspendAll")),
            ],
        ),
        (
            "GpTailWrong",
            vec![
                ("spi_flash_op_lock", lock_with("1082161928")),
                ("vTaskSuspendAll", with_gp("vTaskSuspendAll")),
            ],
        ),
        (
            "GpCallNotHeld",
            vec![
                ("charge_pump_init", fixture("charge_pump_init")),
                ("efuse_hal_blk_version", with_gp("efuse_hal_blk_version")),
            ],
        ),
        (
            "GpLeafWrong",
            vec![(
                "instance",
                mutate(
                    &fixture("instance"),
                    "gp: int(__global_pointer$)",
                    "gp: int(1082161928)",
                ),
            )],
        ),
    ] {
        let set = set_of(&fns, &[]);
        assert!(!set.members[0].outcome.accepted(), "{id}");
        mods.push((module(&set, id), false, "Prog.ok code prog = true"));
    }
    let set = set_of(
        &[("spi_flash_op_lock", lock.clone())],
        &[("vTaskSuspendAll", with_gp("vTaskSuspendAll"))],
    );
    assert!(!set.members[0].outcome.accepted(), "GpAssumedNotHeld");
    mods.push((
        module(&set, "GpAssumedNotHeld"),
        false,
        "Prog.okA code assumed prog = true",
    ));
    // (unit U22a) a call lends a range of an argument borrow: the firmware's systimer_hal_init
    // passes its 4 bytes `hal` to the ROM's function of the same name (`rom:`), through the ROM's
    // jump-table entry; refused: the caller's range read-only, too short, or not known to miss a
    // global variable of the caller
    let rom = nocompiler_typed::rv32::rom::Rom::read(
        common::root()
            .join("tests/rv32/fixtures/esp32c61_rev100_rom.elf")
            .to_str()
            .unwrap(),
    )
    .unwrap();
    let hal = fixture("systimer_hal_init");
    let lend = |caller: String| -> SetChecked {
        let callee = fixture("systimer_hal_init.rom");
        nocompiler_typed::rv32::check_set_rom(
            &elf,
            Some(&rom),
            &[
                ("systimer_hal_init", caller.as_str()),
                ("rom:systimer_hal_init", callee.as_str()),
            ],
            &[],
        )
        .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    let set = lend(hal.clone());
    assert!(set.members.iter().all(|m| m.outcome.accepted()), "LendOk");
    mods.push((module(&set, "LendOk"), true, ""));
    let bw = "borrow h ↦ bytes[4] rw";
    for (id, caller) in [
        ("LendReadOnly", mutate(&hal, bw, "borrow h ↦ bytes[4] ro")),
        ("LendShort", mutate(&hal, bw, "borrow h ↦ bytes[2] rw")),
        (
            "LendGlobal",
            mutate(&hal, bw, &format!("{bw}\n#:   global xTickCount ro")),
        ),
    ] {
        let set = lend(caller);
        assert!(!set.members[0].outcome.accepted(), "{id}");
        mods.push((module(&set, id), false, "Prog.ok code prog = true"));
    }
    // (unit U22b) a call lends fields: modem_clock_modem_private_fe_configure tail-calls the HAL
    // with the context its field points to, read-only with its two fields; refused: the caller's
    // field another value, the caller without the fields, and a read-write range lent over a
    // field of the caller (systimer_hal_init's `hal` with a field at + 0)
    let fe = "modem_clock_modem_private_fe_configure";
    let fe_hal = "modem_clock_hal_enable_modem_private_fe_clock";
    let set = set_of(&named(&[fe, fe_hal]), &[]);
    assert!(
        set.members.iter().all(|m| m.outcome.accepted()),
        "LendFieldOk"
    );
    mods.push((module(&set, "LendFieldOk"), true, ""));
    let hctx = "bytes[8] ro {0: int(0x600A9C00), 4: int(0x600AF000)}";
    for (id, fns) in [
        (
            "LendFieldWrong",
            vec![
                (
                    fe,
                    mutate(&fixture(fe), "4: int(0x600AF000)", "4: int(0x600AF004)"),
                ),
                (fe_hal, fixture(fe_hal)),
            ],
        ),
        (
            "LendFieldNone",
            vec![
                (fe, mutate(&fixture(fe), hctx, "bytes[8] ro")),
                (fe_hal, fixture(fe_hal)),
            ],
        ),
    ] {
        let set = set_of(&fns, &[]);
        assert!(!set.members[0].outcome.accepted(), "{id}");
        mods.push((module(&set, id), false, "Prog.ok code prog = true"));
    }
    let set = lend(mutate(&hal, bw, "borrow h ↦ bytes[8] rw {0: int(0)}"));
    assert!(!set.members[0].outcome.accepted(), "LendFieldRw");
    mods.push((
        module(&set, "LendFieldRw"),
        false,
        "Prog.ok code prog = true",
    ));
    // A returning call may consume the caller's field only with no exit promise.
    let set = lend(mutate(&hal, bw, "borrow h ↦ bytes[8] rw {0: int(0)} -> {}"));
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    mods.push((module(&set, "LendForget"), true, ""));
    let forged = module(&set, "LendRevive");
    assert!(forged.contains(", fieldsDropped := true"));
    mods.push((
        forged.replace(", fieldsDropped := true", ""),
        false,
        "Prog.ok code prog = true",
    ));
    let mut text = String::from(
        "import NoCompiler.RV32.Sound.Prog\nimport NoCompiler.RV32.Sound.Sat\nimport NoCompiler.RV32.Image\n",
    );
    let mut ranges = Vec::new();
    for (m, _, _) in &mods {
        let body: String = m
            .lines()
            .filter(|l| !l.starts_with("import "))
            .map(|l| format!("{l}\n"))
            .collect();
        let start = text.lines().count() + 1;
        text.push_str(&body);
        ranges.push(start..text.lines().count() + 1);
    }
    let file = dir.path().join("Glob.lean");
    std::fs::write(&file, &text).unwrap();
    let run = lean_check(&lake, &file);
    let msgs = messages(&run.output);
    for (i, (m, rust_ok, refused)) in mods.iter().enumerate() {
        let id = m
            .lines()
            .find_map(|l| l.strip_prefix("namespace "))
            .unwrap()
            .to_string();
        let errors: Vec<&str> = msgs
            .iter()
            .filter(|(n, m)| ranges[i].contains(n) && m.contains(": error"))
            .map(|(_, m)| m.as_str())
            .collect();
        if *rust_ok {
            assert!(errors.is_empty(), "{id}: {errors:?}");
            assert!(
                run.output.contains(&format!(
                    "'{id}.proved' depends on axioms: [propext, Classical.choice, Quot.sound]"
                )),
                "{id}: {}",
                run.output
            );
        } else {
            assert!(
                errors.iter().any(|m| m.contains(refused)),
                "{id}: Rust refuses, Lean must too: {errors:?}"
            );
        }
    }
}
