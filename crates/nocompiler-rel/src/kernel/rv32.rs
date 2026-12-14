//! `nocompiler safe prove ELF [--target riscv32] --function SYM --ann FILE.ann [--function ...]`:
//! the Lean proof that the functions of an ESP32-C61 (RV32IMC) image are memory safe. One function
//! that calls nothing is proved on its own; several given together are a closed set (unit U9b):
//! every function one of them calls is another of them, the module is `lean::set_module`
//! (`Prog.ok` and `Prog.sound` instead of `Fn.check_sound`, the segments' `Code.Disjoint`, a
//! `meets_i`, `pre_sat_i` and `proved_i` for each, and `proved` for all), one Lean run proves them
//! all, and no callee is assumed.
//!
//! `--assume SYM=FILE.ann` (unit U9c) names a callee that is not proved: its bytes join the image,
//! the signature is the `.ann`'s, `rv32::assume::screen` refuses it if its disassembly visibly
//! calls out, has no return path, accesses the peripheral window in a way the model has no step
//! for (a store into a block of `ioDeny`, a byte or half-word) or reads it in a loop (unit U14d),
//! writes gp, or accesses a constant address outside the window that no global variable of its
//! signature holds (unit U15d), and the module (`Prog.okA`, `Prog.soundA`) states `meets_i`,
//! `proved_i` and `proved` under the hypothesis `hA : ∀ p ∈ assumed, Meets code p.2.2 p.1 T
//! p.2.1`. The result is `proved_assuming (assumes SYM@ADDR: SIG;
//! ...)`, the row's `result` is `proved_assuming` and the ledger lists `callees_assumed`; nothing
//! checks the hypothesis.
//!
//! `--rom ROM.elf` (unit U17a) gives the ESP32-C61 mask ROM (`nocompiler_typed::rv32::rom`, only
//! the file of the pinned sha256): ROM functions join the set or are assumed by name, the ROM
//! jump-table entries the set calls join it with their implementation's signature (listed after
//! the functions given), and a result whose image holds ROM bytes says `rom esp32c61_rev100_rom.elf
//! sha256 …`, and its row and ledger entry carry `rom` (file, name, sha256). What follows is the
//! one-function case.
//!
//! The Rust checker (`nocompiler_typed::rv32`) decides the function first and is only a filter:
//! a function it rejects is not sent to Lean (for a set, none of the set is). For an accepted one a witness is looked for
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
//! appends the JSON row `safe prove` writes for every function; `--ledger` writes the ledger. A
//! function that reads or writes the peripheral window gets `peripheral reads B, ...; ` and
//! `peripheral writes B, ...; ` before `theorem`, and `peripherals` (`reads`, `writes`) in its row
//! and ledger entry (unit U14d): the Rust checker's report, which no theorem states. In the same
//! way a function that reads or writes a global variable gets `global reads G, ...; ` and `global
//! writes G, ...; ` before them, and `globals` (`reads`, `writes`) in its row and ledger entry
//! (unit U15d).
//!
//! (Unit U20b) A function that calls or jumps to a stop (`rv32::STOPS`: the firmware's `abort` and
//! `__assert_func`, which never return to their caller) at a live point has stops in its record,
//! its theorem is `MeetsStop ... stops` (it meets its signature or reaches one of them), and its
//! result is `proved_may_stop (stops NAME@ADDR, ...; ...)`, exit 0; its row's `result` is
//! `proved_may_stop` and its row and ledger entry list `stops` (name, address). The other functions
//! of the set are `proved` as before. With assumed callees the result stays `proved_assuming`, and
//! the line and the row list the stops too.
//!
//! (Unit U23b) A function whose signature is `partial` states `MeetsP ... stops` (it meets its
//! signature without termination, or reaches one of its stops: every prefix of every run is safe,
//! and a run that returns does so as the signature says), and its result is `proved_may_loop
//! (loops NAME+OFF@ADDR, ...; ...)`, exit 0: the `loops` are the heads of its loops without
//! `decreases` (the record's, not trusted). Its row's `result` is `proved_may_loop` and its row and
//! ledger entry list `loops` (function, offset, address), and `stops` when it has them. The order of
//! the words is `proved_assuming` > `proved_may_loop` > `proved_may_stop` > `proved`: with assumed
//! callees the result stays `proved_assuming`, and the line and the row list the loops too.
//! `proved` and `proved_may_stop` still mean that every run returns (or stops). (Unit U23c) A
//! `partial` function may call or tail-call `partial` callees: the line's `loops` then lists `via
//! CALLEE` for each, and its row and ledger entry `partial_callees`. An assumed callee may be
//! `partial`: the hypothesis is then its `MeetsP`.
//! Exit 0 proved, 1 not proved, 2 usage, 3 invalid input.

use super::{Args, Opts, ident, rel, run_job};
use nocompiler_typed::{
    lean_runtime,
    prove::{AxiomPolicy, Evidence},
    rv32::{Checked, cli, lean, rom, witness},
    target::Target,
};
use serde_json::{Map, Value, json};
use std::io::Write as _;
use std::path::Path;
use std::process::ExitCode;

const TARGET_NOTE: &str =
    "--target, --function, --ann, --assume and --rom name functions of a riscv32 ELF32 image";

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
        if !a.function.is_empty()
            || !a.ann.is_empty()
            || !a.assume.is_empty()
            || a.rom.is_some()
            || a.target.is_some()
        {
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
    if a.function.is_empty() || a.ann.is_empty() {
        return Some(cli::invalid(
            "riscv32: safe prove takes functions of an ELF32 image: give --function SYM and --ann FILE.ann (once for each function of the closed set)",
        ));
    }
    Some(prove(a, o, file))
}

/// One function of the set, as the output and the rows have it.
struct Entry<'a> {
    name: &'a str,
    loop_owner: &'a str,
    callees: Vec<String>,
    /// The blocks of the peripheral window it reads and writes (a report, unit U14d).
    io: nocompiler_typed::rv32::check::IoBlocks,
    /// The global variables it reads and writes (a report, unit U15d).
    globals: nocompiler_typed::rv32::check::Globals,
    /// (Unit U20b) The stops its theorem names (address, name).
    stops: Vec<(u32, String)>,
    /// (Unit U23b) `Some` for a `partial` function: the heads of its loops without `decreases`
    /// (offset, address), and the line's text for them.
    loops: Option<(Vec<(u32, u32)>, String)>,
    /// (Unit U23c) The `partial` callees it calls or tail-calls.
    partial_callees: Vec<String>,
}

fn prove(a: &Args, o: &Opts, file: &str) -> ExitCode {
    let set = match cli::load_set(file, a.rom.as_deref(), &a.function, &a.ann, &a.assume) {
        Ok(s) => s,
        Err(code) => return code,
    };
    // the functions in the order they were given, then the ROM jump-table entries (unit U17a)
    let names: Vec<String> = a.function.iter().chain(&set.stubs).cloned().collect();
    let given: Vec<&Checked> = names
        .iter()
        .filter_map(|n| set.members.iter().find(|m| &m.record.name == n))
        .collect();
    let rom = set
        .rom
        .as_deref()
        .map(|path| json!({ "file": rel(path), "name": rom::FILE, "sha256": rom::SHA256 }));
    let entries: Vec<Entry> = given
        .iter()
        .map(|m| Entry {
            name: &m.record.name,
            loop_owner: m.record.loop_owner(),
            // the callees proved in the same run (an assumed one is listed apart)
            callees: m
                .record
                .callees
                .iter()
                .filter(|c| !set.assumed.iter().any(|a| a.name == c.name))
                .map(|c| c.name.clone())
                .collect(),
            io: m.io_blocks(),
            globals: m.globals(),
            stops: m.record.stops.clone(),
            loops: m
                .record
                .sig
                .partial
                .then(|| (m.record.spins(), cli::loops_text(&m.record))),
            partial_callees: m
                .record
                .partial_callees()
                .iter()
                .map(|n| n.to_string())
                .collect(),
        })
        .collect();
    let n = set.members.len();
    let mut rows: Vec<(&'static str, Map<String, Value>)> = Vec::new();
    let mut proved = false;
    let rejected = set.members.iter().any(|m| !m.outcome.accepted());
    let witnesses: Vec<Result<witness::Witness, String>> = set
        .members
        .iter()
        .map(|m| {
            if m.outcome.accepted() {
                witness::find_in(&m.record, &set.image)
            } else {
                Err(String::new())
            }
        })
        .collect();
    if rejected {
        // some function is rejected by the Rust checker: the set is not sent to Lean (a caller's
        // `Prog.ok` needs every callee accepted)
        for m in &given {
            if m.outcome.accepted() {
                println!(
                    "{}: checked, but not sent to Lean (another function of the set is rejected)",
                    m.record.name
                );
            } else {
                cli::print_rejects(&m.record.name, m);
                println!(
                    "{}: not proved (the Rust checker rejects it; Lean was not run)",
                    m.record.name
                );
            }
            rows.push(("rejected", rejected_row(file, &m.record.name)));
        }
    } else if let Some((m, why)) = set
        .members
        .iter()
        .zip(&witnesses)
        .find_map(|(m, w)| w.as_ref().err().map(|e| (m, e)))
    {
        // the Rust checker accepts, but no entry state satisfies a precondition: whatever Lean
        // proved would hold vacuously, so it is not run
        println!("{}: REJECTED [sig] {why}", m.record.name);
        println!(
            "{}: not proved (the precondition cannot hold; Lean was not run)",
            m.record.name
        );
        for e in &entries {
            rows.push(("rejected", rejected_row(file, e.name)));
        }
    } else {
        let parts: Vec<lean::Member> = set
            .members
            .iter()
            .zip(&witnesses)
            .filter_map(|(m, w)| {
                w.as_ref().ok().map(|witness| lean::Member {
                    f: &m.record,
                    witness,
                })
            })
            .collect();
        let first = ident(&a.function[0]);
        let (id, text, audit) = if n == 1 && set.assumed.is_empty() && set.image.segs.len() == 1 {
            let m = &set.members[0];
            let id = format!("fn_{first}");
            let text = lean::module(
                &m.record,
                &m.code,
                &m.outcome,
                witnesses[0].as_ref().ok(),
                &format!("RV32Prove.{id}"),
            );
            let audit = lean::audit(&text, &m.record.stop_addrs(), m.record.sig.partial);
            (id, text, audit)
        } else {
            let id = format!("set_{first}");
            let text =
                lean::set_module(&parts, &set.assumed, &set.image, &format!("RV32Prove.{id}"));
            let stops: Vec<Vec<u32>> = set.members.iter().map(|m| m.record.stop_addrs()).collect();
            let partial: Vec<bool> = set.members.iter().map(|m| m.record.sig.partial).collect();
            let audit = lean::audit_set(&text, &stops, &partial, &set.assumed);
            (id, text, audit)
        };
        let theorem = format!("RV32Prove.{id}.proved");
        let mut result = lean_row(o, &text, audit, &id, &theorem);
        proved = result.get("result").and_then(Value::as_str) == Some("proved");
        // a theorem with a hypothesis about callees is `proved_assuming`, and says which
        let assuming = proved && !set.assumed.is_empty();
        if assuming {
            result.insert("result".into(), json!("proved_assuming"));
            result.insert(
                "assumes".into(),
                Value::Array(
                    set.assumed
                        .iter()
                        .map(|c| {
                            let mut a = json!({
                                "name": c.name,
                                "address": format!("{:#010x}", c.code.base),
                                "signature": c.sig_text,
                                "bytes": 2 * c.code.halves.len(),
                            });
                            // (U20c) an assumed callee that may stop: the stops its screen found
                            if !c.stops.is_empty() {
                                a["stops"] = stops_json(&c.stops);
                            }
                            a
                        })
                        .collect(),
                ),
            );
        }
        for e in &entries {
            let mut row = Map::from_iter([
                ("file".into(), json!(rel(file))),
                ("function".into(), json!(e.name)),
                ("target".into(), json!("riscv32")),
                ("theorem".into(), json!(theorem)),
                ("set".into(), json!(names)),
                ("callees".into(), json!(e.callees)),
                (
                    "globals".into(),
                    json!({ "reads": e.globals.reads, "writes": e.globals.writes }),
                ),
                (
                    "peripherals".into(),
                    json!({ "reads": e.io.reads, "writes": e.io.writes }),
                ),
            ]);
            if let Some(r) = &rom {
                row.insert("rom".into(), r.clone());
            }
            row.extend(result.clone());
            if !e.stops.is_empty() {
                row.insert("stops".into(), stops_json(&e.stops));
                if proved && !assuming {
                    row.insert("result".into(), json!("proved_may_stop"));
                }
            }
            if let Some((spins, _)) = &e.loops {
                row.insert(
                    "loops".into(),
                    Value::Array(
                        spins
                            .iter()
                            .map(|(off, a)| {
                                json!({
                                    "function": e.loop_owner,
                                    "offset": format!("{off:#x}"),
                                    "address": format!("{a:#010x}"),
                                })
                            })
                            .collect(),
                    ),
                );
                if !e.partial_callees.is_empty() {
                    row.insert("partial_callees".into(), json!(e.partial_callees));
                }
                if proved && !assuming {
                    row.insert("result".into(), json!("proved_may_loop"));
                }
            }
            rows.push(("checked", row));
        }
        if proved {
            let word = if assuming {
                "proved_assuming"
            } else {
                "proved"
            };
            let assumes = cli::assumes_note(&set.assumed);
            let assumes = assumes
                .strip_prefix("; ")
                .map_or(String::new(), |t| format!("{t}; "));
            let axioms = result
                .get("axioms")
                .and_then(Value::as_array)
                .map(|a| a.iter().filter_map(Value::as_str).collect::<Vec<_>>())
                .unwrap_or_default();
            let peak = result
                .get("peak_kb")
                .and_then(Value::as_u64)
                .map(|kb| format!(", peak {} MB", kb >> 10))
                .unwrap_or_default();
            let secs = result.get("seconds").and_then(Value::as_f64).unwrap_or(0.0);
            let axioms = if axioms.is_empty() {
                "none".to_string()
            } else {
                axioms.join(", ")
            };
            for e in &entries {
                let word = if assuming {
                    word
                } else if e.loops.is_some() {
                    "proved_may_loop"
                } else if !e.stops.is_empty() {
                    "proved_may_stop"
                } else {
                    word
                };
                let loops = e
                    .loops
                    .as_ref()
                    .map_or(String::new(), |(_, text)| format!("{text}; "));
                let stops = if e.stops.is_empty() {
                    String::new()
                } else {
                    format!("{}; ", cli::stops_text(&e.stops))
                };
                let closed = if n == 1 {
                    String::new()
                } else {
                    format!(
                        "{} set of {n}: {}{}; ",
                        if assuming { "proved" } else { "closed" },
                        names.join(", "),
                        if e.callees.is_empty() {
                            String::new()
                        } else {
                            format!("; calls {}", e.callees.join(", "))
                        }
                    )
                };
                let notes = format!(
                    "{}{}{}",
                    cli::rom_note(&set),
                    cli::globals_note(&e.globals),
                    cli::io_note(&e.io)
                );
                let notes = notes
                    .strip_prefix("; ")
                    .map_or(String::new(), |t| format!("{t}; "));
                println!(
                    "{}: {word} ({loops}{stops}{assumes}{closed}{notes}theorem {theorem}; axioms {axioms}; {secs:.1} s{peak})",
                    e.name
                );
            }
        } else {
            for e in &entries {
                println!(
                    "{}: NOT PROVED ({}): {}",
                    e.name,
                    result.get("result").and_then(Value::as_str).unwrap_or("?"),
                    result.get("error").and_then(Value::as_str).unwrap_or("")
                );
            }
        }
    }
    if let Some(path) = &a.out {
        let written = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .and_then(|mut fh| {
                rows.iter()
                    .try_for_each(|(_, row)| writeln!(fh, "{}", Value::Object(row.clone())))
            });
        if let Err(e) = written {
            return cli::invalid(format!("{path}: {e}"));
        }
    }
    if let Some(path) = &a.ledger
        && let Err(e) = write_ledger(path, &rows)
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

/// (Unit U20b) The stops of a row and a ledger entry: name and address of each.
fn stops_json(stops: &[(u32, String)]) -> Value {
    Value::Array(
        stops
            .iter()
            .map(|(a, n)| json!({ "name": n, "address": format!("{a:#010x}") }))
            .collect(),
    )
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
fn lean_row(
    o: &Opts,
    text: &str,
    audit: Result<(), String>,
    id: &str,
    theorem: &str,
) -> Map<String, Value> {
    if let Err(why) = audit {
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
    // Large RV32 records can exhaust Lean's default per-declaration fuel
    // even with ample memory and wall time. Keep both external limits intact.
    run_job(
        o,
        &f,
        &evidence,
        &format!("rv32_{id}"),
        Map::new(),
        lean_runtime::Mode::EnvHeartbeats(800_000),
    )
}

/// The ledger of the riscv32 functions of one run, in the shape of the other targets': the Rust
/// checker's status for each, marked proved when the kernel proved it. A proved function lists
/// the callees it was proved with (`callees_proved`, all in the same run) and no assumed one
/// (`callees_assumed`).
fn write_ledger(path: &str, rows: &[(&'static str, Map<String, Value>)]) -> Result<(), String> {
    let mut funcs = Vec::new();
    for (status, row) in rows {
        let result = row.get("result").and_then(Value::as_str);
        let assuming = result == Some("proved_assuming");
        let may_stop = row.get("stops").is_some();
        // (U23b) a `partial` function: its theorem is `MeetsP`
        let may_loop = row.get("loops").is_some();
        // (U20c) an assumed callee that may stop makes the hypothesis `MeetsStop`
        let assumes_stop = row
            .get("assumes")
            .and_then(Value::as_array)
            .is_some_and(|v| v.iter().any(|a| a.get("stops").is_some()));
        let proved = result == Some("proved")
            || result == Some("proved_may_stop")
            || result == Some("proved_may_loop")
            || assuming;
        let name = row.get("function").cloned().unwrap_or(Value::Null);
        let mut e = Map::new();
        e.insert("name".into(), name);
        e.insert(
            "status".into(),
            json!(if assuming {
                "proved_assuming"
            } else if proved && may_loop {
                "proved_may_loop"
            } else if proved && may_stop {
                "proved_may_stop"
            } else if proved {
                "proved"
            } else {
                status
            }),
        );
        let mut kernel = Map::new();
        for key in ["result", "seconds", "peak_kb"] {
            if let Some(v) = row.get(key).filter(|v| !v.is_null()) {
                kernel.insert(key.into(), v.clone());
            }
        }
        e.insert("kernel".into(), Value::Object(kernel));
        for key in [
            "globals",
            "peripherals",
            "stops",
            "loops",
            "partial_callees",
        ] {
            if let Some(v) = row.get(key) {
                e.insert(key.into(), v.clone());
            }
        }
        if proved {
            e.insert(
                "evidence".into(),
                json!({
                    "lean_module": if row.get("rom").is_some() {
                        "nocompiler safe prove --target riscv32 (the functions' bytes from the ELF and the ROM image)"
                    } else {
                        "nocompiler safe prove --target riscv32 (the functions' bytes from the ELF)"
                    },
                    "theorem": format!(
                        "{} : {}for every function of the set, {} ∧ (∃ a s, Entry fn.fullDom fn.entry s ∧ (Sig.spec fn.sig T).pre a s ∧ Protected code ..) ∧ (∃ m, code.Loaded m)",
                        row["theorem"].as_str().unwrap_or(""),
                        if assuming && assumes_stop {
                            "for every T, if (hA : ∀ p ∈ assumed, MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2: each assumed callee meets its signature or reaches one of its `stops`), then "
                        } else if assuming {
                            "for every T, if (hA : ∀ p ∈ assumed, Meets code p.2.2 p.1 T p.2.1), then "
                        } else {
                            ""
                        },
                        if may_loop {
                            "Meets code fn.fullDom fn.entry T fn.sig, or for a function with stops MeetsStop code fn.fullDom fn.entry T fn.sig stops, or for a `partial` function MeetsP code fn.fullDom fn.entry T fn.sig stops (this one: without termination, every prefix of every run is safe and a run that returns does so as its signature says, or it reaches one of `stops`, if any)"
                        } else if may_stop {
                            "Meets code fn.fullDom fn.entry T fn.sig, or for a function with stops MeetsStop code fn.fullDom fn.entry T fn.sig stops (this one: it meets its signature or reaches one of `stops`)"
                        } else {
                            "Meets code fn.fullDom fn.entry T fn.sig"
                        }
                    ),
                    "axioms": row.get("axioms"),
                    "set": row.get("set"),
                    "callees_proved": row.get("callees"),
                    "callees_assumed": row.get("assumes").cloned().unwrap_or(json!([])),
                    "rom": row.get("rom"),
                }),
            );
        }
        funcs.push(Value::Object(e));
    }
    let file = rows.first().and_then(|(_, r)| r.get("file")).cloned();
    let led = json!({
        "checker": "nocompiler safe prove",
        "meaning": "proved: Prog.sound with a kernel proof of Prog.ok on the functions' bytes (standard axioms only), stating Meets for every token meaning and for every function of the closed set, together with a kernel proof that the image's segments are disjoint and that some entry state satisfies each precondition (so Meets is not vacuous); no callee is assumed: each is proved in the same run; proved_assuming: the same theorem under a hypothesis (hA) that each assumed callee (`callees_assumed`: name, address, signature), run on its own bytes in the image, meets its signature, which nothing checks (a callee that accesses a peripheral register in a way the model has no step for, such as a store into a block of ioDeny, touches memory its signature does not name, such as a global variable it has no `global` line for, never returns or breaks its signature makes the hypothesis false and the result vacuous; the Rust screen refuses the visible cases only); rom: when the image holds bytes of the ESP32-C61 mask ROM image (`--rom`; its file, name and sha256), the theorem is about those bytes and the result rests on the chip's mask ROM holding them (docs/isa/trust.md, ROM-1); checked: the Rust checker alone (trusted); rejected: the Rust checker rejects it, or no entry state satisfies the precondition; peripherals: the blocks of the peripheral window (by the names of ESP-IDF reg_base.h) that the Rust checker sees each function read and write, a report that no theorem states; globals: the global variables (the symbols of the `global` lines, or the numbers of a borrow whose base and length are numbers) that the Rust checker sees each function's own loads and stores read and write, a report that no theorem states (the theorem bounds the ranges a function may touch, by its signature); proved_may_stop: as proved, but the function's theorem is MeetsStop with its `stops` (name, address: the firmware's abort and __assert_func it calls or jumps to on a path the facts allow): every run returns as its signature says or reaches the entry of one of them, which never returns to the caller on the chip (docs/isa/trust.md, ABORT-1); proved still means that every run returns; a caller's stops include its callees' (unit U20c), and an assumed callee's `stops` (in `callees_assumed`, the ones the screen found) make the hypothesis MeetsStop with them; proved_may_loop: the function's signature is `partial`, and its theorem is MeetsP with its stops (an empty list when it has none): every prefix of every run is safe (inside the function's permissions, never stuck, sp kept), and a run that leaves the function has returned as its signature says or reached one of its stops; it does not say that the function returns: a run may go on for ever (docs/isa/trust.md, Results that may not terminate); `loops` lists the heads of its loops without `decreases` (function, offset, address), taken from the untrusted record (the theorem does not say that only those may spin); proved and proved_may_stop still mean that every run returns or stops; with assumed callees the result is proved_assuming and `loops` is listed too; partial_callees: the callees of a proved_may_loop function that are `partial` themselves (unit U23c), each listed in the line's `loops` as `via` it (the row's and the entry's `loops` list only the function's own heads); an assumed callee whose signature is `partial` makes the hypothesis MeetsP for it",
        "files": [{ "file": file, "target": "riscv32", "functions": funcs }],
    });
    let text = serde_json::to_string_pretty(&led).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))
}
