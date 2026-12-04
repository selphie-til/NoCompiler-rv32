//! `nocompiler safe prove ELF [--target riscv32] --function SYM --ann FILE.ann`: the Lean proof
//! that one function of an ESP32-C61 (RV32IMC) image is memory safe.
//!
//! The Rust checker (`nocompiler_typed::rv32`) decides the function first and is only a filter:
//! a function it rejects is not sent to Lean. For an accepted one a witness is looked for
//! (`rv32::witness::find`: an entry state satisfying the precondition); none means `REJECTED
//! [sig] the precondition has no satisfying assignment found` and Lean is not run, because
//! `Meets` would hold vacuously. Otherwise the module of `rv32::lean::module` is written: `def
//! code` holds the function's parcels as read from the ELF, the record is the `Fn` the checker
//! decided, and the theorems
//!
//! ```text
//! theorem meets (T : TokEnv) :
//!     Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig := fn.check_sound code T chk
//! theorem pre_sat (T : TokEnv) :
//!     ∃ a s, Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧ (Sig.spec fn.sig T).pre a s
//! theorem proved (T : TokEnv) : Meets ... ∧ ∃ a s, ... := ⟨meets T, pre_sat T⟩
//! ```
//!
//! follow from `theorem chk : fn.check code = true := by decide +kernel` and the witness (`pre_sat`
//! is `Fn.pre_sat` with `decide +kernel` on the witness). The kernel checks it with `kernel.rs`'s
//! one Lean job (`run_job`: memory limit, timeout, `lake env lean`), and the result is `proved`
//! only when
//!
//! * the text passed `lean::audit` (no `sorry`, `native_decide`, `axiom` or the other banned
//!   words; exactly the theorems `chk`, `meets`, `pre_sat` and `proved`, as the generator writes
//!   them), and
//! * Lean accepted it without an error line, and
//! * `Lean.collectAxioms` on `RV32Prove.fn_<sym>.proved` (which uses `meets` and `pre_sat`) is a
//!   subset of `propext`, `Classical.choice` and `Quot.sound`.
//!
//! `checked` (the Rust checker alone) and `proved` are different words on purpose.
//!
//! Output, one line: `nc_sum: proved (theorem ...; axioms ...; 7.9 s)`, or `nc_sum: REJECTED ...`
//! lines as `safe check` prints them, or `nc_sum: NOT PROVED (result): first error line`. `--out`
//! appends the JSON row `safe prove` writes for every function; `--ledger` writes the ledger.
//! Exit 0 proved, 1 not proved, 2 usage, 3 invalid input.

use super::{Args, Opts, ident, rel, run_job};
use nocompiler_typed::{
    lean_runtime,
    prove::{AxiomPolicy, Evidence},
    rv32::{cli, lean, witness},
    target::Target,
};
use serde_json::{Map, Value, json};
use std::io::Write as _;
use std::path::Path;
use std::process::ExitCode;

const TARGET_NOTE: &str =
    "--target, --function and --ann name one function of a riscv32 ELF32 image";

fn is_rv32_elf(file: &str) -> bool {
    std::fs::read(file).ok().and_then(|b| Target::of_elf(&b)) == Some(Target::Riscv32)
}

fn usage(msg: impl std::fmt::Display) -> Option<ExitCode> {
    eprintln!("{msg}");
    Some(ExitCode::from(2))
}

/// `None` when the arguments are not about a riscv32 image (the other targets go on as before).
pub(super) fn run(a: &Args, o: &Opts) -> Option<ExitCode> {
    if !a.files.iter().any(|f| is_rv32_elf(f)) {
        if a.function.is_some() || a.ann.is_some() || a.target.is_some() {
            return usage(format!(
                "{TARGET_NOTE}; {} is not one",
                a.files.first().map_or("", String::as_str)
            ));
        }
        return None;
    }
    if a.files.len() != 1 {
        return usage("safe prove takes one riscv32 ELF32 image at a time (and its --function)");
    }
    let file = &a.files[0];
    if let Some(t) = a.target
        && t != Target::Riscv32
    {
        return Some(cli::invalid(format!(
            "{file}: expected {}, found riscv32",
            t.as_str()
        )));
    }
    if a.ledger_from.is_some() {
        return Some(cli::invalid(
            "riscv32: --ledger-from rebuilds a ledger from RV64 and AArch64 results; use --ledger with the proof",
        ));
    }
    let (Some(function), Some(ann)) = (&a.function, &a.ann) else {
        return Some(cli::invalid(
            "riscv32: safe prove takes one function of an ELF32 image: give --function SYM and --ann FILE.ann",
        ));
    };
    Some(prove(a, o, file, function, ann))
}

fn prove(a: &Args, o: &Opts, file: &str, function: &str, ann: &str) -> ExitCode {
    let checked = match cli::load(file, function, ann) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let witness = checked
        .outcome
        .accepted()
        .then(|| witness::find(&checked.record, &checked.code));
    let (status, row) = if let Some(Err(why)) = &witness {
        // the Rust checker accepts, but no entry state satisfies the precondition: whatever Lean
        // proved would hold vacuously, so it is not run
        println!("{function}: REJECTED [sig] {why}");
        println!("{function}: not proved (the precondition cannot hold; Lean was not run)");
        ("rejected", rejected_row(file, function))
    } else if let Some(Ok(w)) = &witness {
        let id = format!("fn_{}", ident(function));
        let text = lean::module(
            &checked.record,
            &checked.code,
            &checked.outcome,
            Some(w),
            &format!("RV32Prove.{id}"),
        );
        let theorem = format!("RV32Prove.{id}.proved");
        let mut row = Map::from_iter([
            ("file".into(), json!(rel(file))),
            ("function".into(), json!(function)),
            ("target".into(), json!("riscv32")),
            ("theorem".into(), json!(theorem)),
        ]);
        let result = lean_row(o, &text, &id, &theorem);
        row.extend(result);
        ("checked", row)
    } else {
        cli::print_rejects(function, &checked);
        println!("{function}: not proved (the Rust checker rejects it; Lean was not run)");
        ("rejected", rejected_row(file, function))
    };
    let proved = row.get("result").and_then(Value::as_str) == Some("proved");
    if proved {
        let axioms = row
            .get("axioms")
            .and_then(Value::as_array)
            .map(|a| a.iter().filter_map(Value::as_str).collect::<Vec<_>>())
            .unwrap_or_default();
        let peak = row
            .get("peak_kb")
            .and_then(Value::as_u64)
            .map(|kb| format!(", peak {} MB", kb >> 10))
            .unwrap_or_default();
        println!(
            "{function}: proved (theorem {}; axioms {}; {:.1} s{peak})",
            row["theorem"].as_str().unwrap_or(""),
            if axioms.is_empty() {
                "none".to_string()
            } else {
                axioms.join(", ")
            },
            row.get("seconds").and_then(Value::as_f64).unwrap_or(0.0),
        );
    } else if status == "checked" {
        println!(
            "{function}: NOT PROVED ({}): {}",
            row.get("result").and_then(Value::as_str).unwrap_or("?"),
            row.get("error").and_then(Value::as_str).unwrap_or("")
        );
    }
    if let Some(path) = &a.out {
        let written = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .and_then(|mut fh| writeln!(fh, "{}", Value::Object(row.clone())));
        if let Err(e) = written {
            return cli::invalid(format!("{path}: {e}"));
        }
    }
    if let Some(path) = &a.ledger
        && let Err(e) = write_ledger(path, status, &row)
    {
        eprintln!("{e}");
        return ExitCode::from(1);
    }
    if proved {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The row of a function that is not sent to Lean.
fn rejected_row(file: &str, function: &str) -> Map<String, Value> {
    Map::from_iter([
        ("file".into(), json!(rel(file))),
        ("function".into(), json!(function)),
        ("target".into(), json!("riscv32")),
        ("result".into(), json!("rejected")),
    ])
}

/// Audit the text, run it in Lean as `kernel.rs` runs every proof, and classify the result:
/// the row's `result`, `seconds`, `peak_kb`, `axioms`, `returncode` and `error`.
fn lean_row(o: &Opts, text: &str, id: &str, theorem: &str) -> Map<String, Value> {
    if let Err(why) = lean::audit(text) {
        return Map::from_iter([
            ("result".into(), json!("audit-failed")),
            ("error".into(), json!(why)),
        ]);
    }
    let evidence = Evidence {
        theorem,
        policy: AxiomPolicy::Kernel,
    };
    let tmp = match lean_runtime::workspace("kernelcheck-rv32-", None) {
        Ok(t) => t,
        Err(e) => {
            return Map::from_iter([
                ("result".into(), json!("lean-error")),
                ("error".into(), json!(e.to_string())),
            ]);
        }
    };
    let f = tmp.path().join(format!("prove_{id}.lean"));
    if let Err(e) = std::fs::write(&f, evidence.module(text)) {
        return Map::from_iter([
            ("result".into(), json!("lean-error")),
            ("error".into(), json!(format!("{}: {e}", f.display()))),
        ]);
    }
    if let Some(dir) = &o.log_dir {
        let _ = std::fs::write(Path::new(dir).join(format!("rv32_{id}.lean")), text);
    }
    run_job(o, &f, &evidence, &format!("rv32_{id}"), Map::new())
}

/// The ledger of one riscv32 function, in the shape of the other targets': the Rust checker's
/// status, marked proved when the kernel proved it.
fn write_ledger(path: &str, status: &str, row: &Map<String, Value>) -> Result<(), String> {
    let proved = row.get("result").and_then(Value::as_str) == Some("proved");
    let name = row.get("function").cloned().unwrap_or(Value::Null);
    let mut e = Map::new();
    e.insert("name".into(), name);
    e.insert(
        "status".into(),
        json!(if proved { "proved" } else { status }),
    );
    let mut kernel = Map::new();
    for key in ["result", "seconds", "peak_kb"] {
        if let Some(v) = row.get(key).filter(|v| !v.is_null()) {
            kernel.insert(key.into(), v.clone());
        }
    }
    e.insert("kernel".into(), Value::Object(kernel));
    if proved {
        e.insert(
            "evidence".into(),
            json!({
                "lean_module": "nocompiler safe prove --target riscv32 (the function's bytes from the ELF)",
                "theorem": format!(
                    "{} : Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig ∧ ∃ a s, Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧ (Sig.spec fn.sig T).pre a s",
                    row["theorem"].as_str().unwrap_or("")
                ),
                "axioms": row.get("axioms"),
                "callees_assumed": [],
            }),
        );
    }
    let led = json!({
        "checker": "nocompiler safe prove",
        "meaning": "proved: Fn.check_sound with a kernel proof of fn.check on the function's bytes (standard axioms only), stating Meets for every token meaning, together with a kernel proof that some entry state satisfies the precondition (so Meets is not vacuous); checked: the Rust checker alone (trusted); rejected: the Rust checker rejects it, or no entry state satisfies the precondition",
        "files": [{ "file": row.get("file"), "target": "riscv32", "functions": [Value::Object(e)] }],
    });
    let text = serde_json::to_string_pretty(&led).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))
}
