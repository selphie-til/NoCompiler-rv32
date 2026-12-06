//! `nocompiler-typed check FILE.s [--ledger OUT.json] [--states] [--image LINKED.elf] …`
//!
//! Checks every safe function of a typed assembly file. Exit status 0 when all pass, 1 when
//! one is rejected or a requested proof is unavailable, 2 on usage, 3 on invalid input.

use crate::target::Target;
use crate::{asm, check, ledger};
use clap::{Args, Parser, Subcommand, ValueEnum};
use std::process::ExitCode;

pub(crate) fn finish_ledger(
    mut report: serde_json::Value,
    target: Target,
    accepted: bool,
    proof_attempt: Option<serde_json::Value>,
) -> serde_json::Value {
    use serde_json::json;
    report["schema_version"] = json!(1);
    report["target"] = json!(target.as_str());
    report["checker_status"] = json!(if accepted { "accepted" } else { "rejected" });
    report["status"] = json!(match (accepted, proof_attempt.as_ref()) {
        (false, _) => "checker-rejected",
        (true, None) => "checker-accepted",
        (true, Some(attempt)) if attempt["status"] == "proved" => "proved",
        (true, Some(_)) => "unknown",
    });
    if let Some(attempt) = proof_attempt {
        report["proof_attempt"] = attempt;
    }
    report
}

pub(crate) fn input_error(error: impl std::fmt::Display) -> ExitCode {
    eprintln!("{error}");
    ExitCode::from(3)
}

/// The refusal of a target with no checker yet: the message, and exit status 3 (an input the
/// tool does not take).
fn refuse(target: Target) -> Option<ExitCode> {
    target.unsupported().map(input_error)
}

#[derive(Clone, Copy, ValueEnum)]
enum LoopMode {
    Natural,
    Interval,
}

#[derive(Args)]
pub struct CheckArgs {
    file: String,
    #[arg(long, value_parser = parse_target)]
    target: Option<crate::target::Target>,
    #[arg(long)]
    pub(crate) ledger: Option<String>,
    #[arg(long)]
    pub(crate) states: bool,
    #[arg(long)]
    pub(crate) object: Option<String>,
    #[arg(long)]
    pub(crate) image: Option<String>,
    #[arg(long)]
    pub(crate) export_lean: Option<String>,
    #[arg(long)]
    pub(crate) export_json: Option<String>,
    #[arg(long, requires_all = ["image", "export_lean"])]
    pub(crate) prove: bool,
    #[arg(long)]
    pub(crate) certs: bool,
    #[arg(long)]
    pub(crate) lean_dir: Option<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
    /// riscv32: a function of the ELF32 image to check (FILE is the image). Repeat it, with an
    /// `--ann` each, to check a closed set: every function the others call is in the set.
    #[arg(long, value_name = "SYM")]
    function: Vec<String>,
    /// riscv32: the annotations of the function given at the same position (`safe annotate`
    /// format, labels `.L<sym>_<hex offset>`).
    #[arg(long, value_name = "FILE.ann")]
    ann: Vec<String>,
    /// riscv32: a callee whose contract is assumed, not proved (`SYM=FILE.ann`: the `.ann` holds
    /// its signature). The result then depends on that contract holding for the callee's bytes.
    #[arg(long, value_name = "SYM=FILE.ann")]
    assume: Vec<String>,
    /// riscv32: the ESP32-C61 mask ROM image (`esp32c61_rev100_rom.elf`, checked by its sha256):
    /// a `--function` or `--assume` name the firmware has no function of is looked up there, and a
    /// call through the ROM's jump table reaches the implementation named in the set.
    #[arg(long, value_name = "ROM.elf")]
    rom: Option<String>,
}

impl CheckArgs {
    pub(crate) fn natural_loops(&self) -> bool {
        matches!(self.loops, LoopMode::Natural)
    }
}

fn parse_target(value: &str) -> Result<crate::target::Target, &'static str> {
    crate::target::Target::parse(value).ok_or("expected riscv64, aarch64 or riscv32")
}

#[derive(Args)]
pub struct LinkArgs {
    #[arg(required = true)]
    files: Vec<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
    #[arg(long)]
    image: Option<String>,
    #[arg(long, requires = "prove")]
    export_lean: Option<String>,
    #[arg(long, requires = "prove")]
    lean_dir: Option<String>,
    #[arg(long, requires = "image")]
    prove: bool,
}

#[derive(Subcommand)]
enum Command {
    /// Check the contracts of a typed assembly file.
    Check(CheckArgs),
    /// Check the contracts of a group of typed assembly files.
    Link(LinkArgs),
}

#[derive(Parser)]
#[command(name = "nocompiler-typed")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// The command line for the standalone checker and the top-level safety command.
pub fn run(args: Vec<String>) -> ExitCode {
    run_named("nocompiler-typed", args)
}

/// Parse the shared safety commands with a name appropriate to the entry point.
pub fn run_named(name: &str, args: Vec<String>) -> ExitCode {
    let cli = match Cli::try_parse_from(std::iter::once(name.to_owned()).chain(args)) {
        Ok(cli) => cli,
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            return ExitCode::from(code as u8);
        }
    };
    match cli.command {
        Command::Check(args) => check_file(args),
        Command::Link(args) => link(args),
    }
}

pub fn link(args: LinkArgs) -> ExitCode {
    let natural = matches!(args.loops, LoopMode::Natural);
    let mut files = Vec::new();
    for path in args.files {
        match read_source(&path) {
            Ok(src) => files.push((path, src)),
            Err(code) => return code,
        }
    }
    if let Some(code) = files
        .iter()
        .find_map(|(_, src)| refuse(Target::detect(src)?))
    {
        return code;
    }
    let r = crate::link::link(
        &files,
        check::Options {
            record: false,
            natural_loops: natural,
        },
    );
    for e in &r.functions {
        println!("{}: {} ({})", e.name, e.status, e.file);
    }
    let mut proved = !args.prove;
    if let (true, Some(img_file)) = (args.prove && r.ok(), &args.image) {
        let bytes = match std::fs::read(img_file) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("{img_file}: {e}");
                return ExitCode::from(3);
            }
        };
        if let Some(code) = Target::of_elf(&bytes).and_then(refuse) {
            return code;
        }
        if Target::of_elf(&bytes) != Some(Target::Riscv64) {
            return input_error(format!("{img_file}: expected an RV64 linked image"));
        }
        let (Ok(image), Ok(text)) = (
            crate::object::symbol_addresses(&bytes),
            crate::object::text_words(&bytes),
        ) else {
            eprintln!("{img_file}: not a linked ELF with .text");
            return ExitCode::from(3);
        };
        let sizes = crate::object::symbol_sizes(&bytes).ok();
        let mut checked = Vec::new();
        for (path, src) in &files {
            let prog = match asm::parse(src) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("{path}:{}: [syntax] {}", e.line, e.msg);
                    return ExitCode::from(3);
                }
            };
            let (ck, rep) = check::check_program_opts(
                &prog,
                check::Options {
                    record: true,
                    natural_loops: natural,
                },
            );
            checked.push((path.clone(), prog, ck, rep));
        }
        let dir = args
            .lean_dir
            .clone()
            .map(std::path::PathBuf::from)
            .unwrap_or_else(crate::prove::default_lean_dir);
        let lean_dir = dir.as_path();
        let result = crate::export::to_lean_linked(&checked, &image, &text, sizes.as_ref())
            .and_then(|m| crate::prove::certgen_text(lean_dir, &m))
            .and_then(|m| {
                if let Some(out) = &args.export_lean {
                    std::fs::write(out, &m).map_err(|e| format!("{out}: {e}"))?;
                }
                crate::prove::run_lean(lean_dir, &m, "prog_meets")
            });
        match result {
            Ok(ax) if crate::prove::standard(&ax) => {
                proved = true;
                println!("prove: prog_meets (axioms: {})", ax.join(", "));
            }
            Ok(ax) => println!("prove: not proved: nonstandard axioms {}", ax.join(", ")),
            Err(e) => println!("prove: not proved: {e}"),
        }
    }
    for (f, e) in &r.errors {
        println!(
            "{f}:{}: [{}] {}",
            e.line,
            e.rule.as_str(),
            e.msg.lines().next().unwrap_or("")
        );
    }
    if r.errors
        .iter()
        .any(|(_, e)| matches!(e.rule, check::Rule::Syntax))
    {
        ExitCode::from(3)
    } else if r.ok() && proved {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// A typed assembly file's text. An ELF32 RISC-V file given in its place (a function's code,
/// not typed assembly) gets the refusal of its target rather than a UTF-8 error.
fn read_source(file: &str) -> Result<String, ExitCode> {
    std::fs::read_to_string(file).map_err(|e| {
        match std::fs::read(file)
            .ok()
            .as_deref()
            .and_then(Target::of_elf)
            .and_then(refuse)
        {
            Some(code) => code,
            None => {
                eprintln!("{file}: {e}");
                ExitCode::from(3)
            }
        }
    })
}

/// `safe check` for riscv32: the functions of an ELF32 image (a closed set) with their `.ann` files. `None` when the
/// arguments are not about riscv32 at all (the other targets go on as before).
fn check_rv32(args: &CheckArgs) -> Option<ExitCode> {
    let is_rv32_elf = std::fs::read(&args.file)
        .ok()
        .and_then(|b| Target::of_elf(&b))
        == Some(Target::Riscv32);
    if !is_rv32_elf {
        if !args.function.is_empty()
            || !args.ann.is_empty()
            || !args.assume.is_empty()
            || args.rom.is_some()
        {
            eprintln!(
                "--function, --ann, --assume and --rom name functions of a riscv32 ELF32 image; {} is not one",
                args.file
            );
            return Some(ExitCode::from(2));
        }
        return None;
    }
    if let Some(t) = args.target
        && t != Target::Riscv32
    {
        return Some(input_error(format!(
            "{}: expected {}, found riscv32",
            args.file,
            t.as_str()
        )));
    }
    if args.function.is_empty() || args.ann.is_empty() {
        return Some(input_error(crate::rv32::cli::NEEDS_FUNCTION));
    }
    if args.function.len() != args.ann.len() {
        return Some(input_error(crate::rv32::cli::UNPAIRED));
    }
    let ignored = [
        ("--prove", args.prove),
        ("--certs", args.certs),
        ("--lean-dir", args.lean_dir.is_some()),
        ("--ledger", args.ledger.is_some()),
        ("--states", args.states),
        ("--object", args.object.is_some()),
        ("--image", args.image.is_some()),
        ("--export-json", args.export_json.is_some()),
    ];
    if let Some((flag, _)) = ignored.iter().find(|(_, set)| *set) {
        return Some(input_error(format!(
            "riscv32: {flag} is not available for riscv32 (the Lean proof is `safe prove ELF --function SYM --ann FILE.ann`)"
        )));
    }
    Some(crate::rv32::cli::run(&crate::rv32::cli::Request {
        file: &args.file,
        functions: &args.function,
        anns: &args.ann,
        assumes: &args.assume,
        rom: args.rom.as_deref(),
        export_lean: args.export_lean.as_deref(),
    }))
}

pub fn check_file(args: CheckArgs) -> ExitCode {
    if let Some(code) = check_rv32(&args) {
        return code;
    }
    let file = &args.file;
    let src = match read_source(file) {
        Ok(src) => src,
        Err(code) => return code,
    };
    let target = args
        .target
        .or_else(|| {
            let bytes = std::fs::read(args.image.as_ref()?).ok()?;
            crate::target::Target::of_elf(&bytes)
        })
        .or_else(|| crate::target::Target::detect(&src))
        .unwrap_or(crate::target::Target::Riscv64);
    match target {
        Target::Aarch64 => return crate::a64::cli::check_file(file, &src, &args),
        Target::Riscv32 => {
            // a typed assembly text (`#! target riscv32`, `--target riscv32`) or an RV32 image
            // given as `--image`: riscv32 is checked from an ELF32 function and its `.ann`
            return input_error(crate::rv32::cli::TEXT_UNSUPPORTED);
        }
        Target::Riscv64 => {}
    }
    let natural = args.natural_loops();
    let CheckArgs {
        ledger: ledger_out,
        object,
        image: image_file,
        prove,
        certs,
        lean_dir,
        states,
        export_lean,
        export_json,
        ..
    } = args;
    let image_bytes = match &image_file {
        None => None,
        Some(p) => match std::fs::read(p) {
            Ok(b) => Some(b),
            Err(e) => {
                eprintln!("{p}: {e}");
                return ExitCode::from(3);
            }
        },
    };
    let image = match &image_bytes {
        None => None,
        Some(b) => match crate::object::symbol_addresses(b) {
            Ok(m) => Some(m),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
    };
    if let (Some(path), Some(bytes)) = (&image_file, &image_bytes)
        && Target::of_elf(bytes) == Some(Target::Aarch64)
    {
        return input_error(format!("{path}: expected riscv64, found aarch64"));
    }
    let prog = match asm::parse(&src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{file}:{}: [syntax] {}", e.line, e.msg);
            return ExitCode::from(3);
        }
    };
    let mut resolved;
    let proof_program = if prove && let Some(image) = &image {
        resolved = prog.clone();
        crate::indirect::resolve_register_calls(&mut resolved, image);
        &resolved
    } else {
        &prog
    };
    let (ck, mut rep) = check::check_program_opts(
        proof_program,
        check::Options {
            record: ledger_out.is_some()
                || states
                || export_lean.is_some()
                || export_json.is_some(),
            natural_loops: natural,
        },
    );
    if let Some(o) = &object {
        match std::fs::read(o) {
            Ok(bytes) => rep.global.extend(crate::object::compare(&prog, &bytes)),
            Err(e) => {
                eprintln!("{o}: {e}");
                return ExitCode::from(3);
            }
        }
    }
    for e in &rep.global {
        println!("{file}:{}: [{}] {}", e.line, e.rule.as_str(), e.msg);
    }
    for f in &rep.funcs {
        let kind = match f.kind {
            Some(crate::syntax::FnKind::Safe) => "safe",
            Some(crate::syntax::FnKind::Unsafe) => "unsafe",
            Some(crate::syntax::FnKind::Extern) => "extern",
            None => "?",
        };
        match &f.error {
            None if kind == "safe" => println!(
                "{}: checked ({} queries, {} µs)",
                f.name, f.nqueries, f.micros
            ),
            None => println!("{}: {kind} (contract assumed, body not checked)", f.name),
            Some(e) => println!(
                "{}: REJECTED {file}:{}: [{}] {}",
                f.name,
                e.line,
                e.rule.as_str(),
                e.msg
            ),
        }
        if states {
            for (ix, line, s) in &f.states {
                println!("  @{ix} line {line}: {s}");
            }
        }
    }
    // the linked .text, for the program's theorem (--prove)
    // the linked .text: for local data symbols' addresses, and the program's theorem (--prove)
    // the linked image's symbol sizes: an external callee's code range
    let sizes = image_bytes
        .as_ref()
        .and_then(|b| crate::object::symbol_sizes(b).ok());
    let text = match &image_bytes {
        Some(b) => match crate::object::text_words(b) {
            Ok(c) => Some(c),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
        None => None,
    };
    let code = if prove { text.clone() } else { None };
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.Typed.Export.{module_id}");
    let mut proof = None;
    let mut partial_proofs = Vec::new();
    let mut proof_attempt = None;
    let mut record_proof = |status: &str, reason: Option<String>| {
        proof_attempt = Some(serde_json::json!({"status": status, "reason": reason}));
    };
    if let Some(out) = &export_lean {
        let text = crate::export::to_lean_text(
            proof_program,
            &ck,
            &rep,
            &module,
            image.as_ref(),
            code.as_ref(),
            text.as_ref(),
            sizes.as_ref(),
        );
        if let Err(e) = std::fs::write(out, &text) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
        // The export contains the accepted functions. A rejected sibling keeps the file's
        // exit status nonzero, while the ledger can still record evidence for that subset.
        let blocked = if !rep.global.is_empty() {
            Some("proof requires a checker report without global errors")
        } else if !rep.funcs.iter().any(|f| f.export.is_some()) {
            Some("proof requires at least one accepted safe function")
        } else {
            None
        };
        if let (true, Some(reason)) = (prove, blocked) {
            record_proof("blocked", Some(reason.into()));
            println!("prove: blocked ({reason})");
        } else if prove {
            let dir = lean_dir
                .clone()
                .map(std::path::PathBuf::from)
                .unwrap_or_else(crate::prove::default_lean_dir);
            let lean_dir = dir.as_path();
            let image = image.as_ref().expect("--prove requires --image");
            let partial = crate::export::partial_leaves(proof_program, &ck, &rep, image);
            let ext = crate::export::externals(proof_program, &ck, &rep, image);
            if let Err(reason) = &partial {
                println!("prove: blocked ({reason})");
                record_proof("blocked", Some(reason.clone()));
            } else if let Ok(Some(leaves)) = partial {
                let path = if certs {
                    format!("{out}.certs.lean")
                } else {
                    out.clone()
                };
                let ids = leaves
                    .iter()
                    .map(|name| {
                        crate::export::lean_ident(name)
                            .trim_matches(['«', '»'])
                            .to_owned()
                    })
                    .collect::<Vec<_>>();
                match crate::prove::PartialProofModule::prepare(
                    lean_dir,
                    text,
                    &module,
                    ids.iter().cloned(),
                    certs,
                ) {
                    Ok(proof_module) => {
                        if certs && let Err(e) = std::fs::write(&path, &proof_module.text) {
                            return input_error(format!("{path}: {e}"));
                        }
                        let mut results = proof_module.audit(lean_dir, &path);
                        let mut errors = Vec::new();
                        for (name, id) in leaves.into_iter().zip(ids) {
                            match results
                                .remove(&id)
                                .unwrap_or_else(|| Err(format!("missing proof job for {name}")))
                            {
                                Ok(crate::prove::AuditedLeaf {
                                    path,
                                    theorem,
                                    axioms,
                                }) => {
                                    println!("prove: {theorem} (axioms: {})", axioms.join(", "));
                                    partial_proofs.push(ledger::Proof {
                                        kind: ledger::ProofKind::Partial,
                                        module: path,
                                        theorem,
                                        axioms,
                                        functions: vec![(name, Vec::new())],
                                        assumes: Vec::new(),
                                    });
                                }
                                Err(e) => {
                                    println!("prove: not proved: {e}");
                                    errors.push(e);
                                }
                            }
                        }
                        if errors.is_empty() {
                            record_proof("proved", None);
                        } else {
                            record_proof("failed", Some(errors.join("\n")));
                        }
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        record_proof("failed", Some(e));
                    }
                }
            } else if let Some(assumes) = ext {
                // --certs: the kernel checks recorded certificates, one theorem per point
                // theorem D, or relative to the external callees' contracts
                let thm = if assumes.is_empty() {
                    "prog_meets"
                } else {
                    "prog_meets_rel"
                };
                let (proof_text, theorem) = if certs {
                    (
                        crate::prove::certify(lean_dir, &text, &module),
                        thm.to_string(),
                    )
                } else {
                    (Ok(text.clone()), format!("{module}.{thm}"))
                };
                let attempt = match &proof_text {
                    Ok(t) => crate::prove::run_lean(lean_dir, t, &theorem),
                    Err(e) => Err(e.clone()),
                };
                let proof_text = proof_text.unwrap_or_default();
                if certs && !proof_text.is_empty() {
                    // the module the proof is in, next to the export
                    if let Err(e) = std::fs::write(format!("{out}.certs.lean"), &proof_text) {
                        return input_error(format!("{out}.certs.lean: {e}"));
                    }
                }
                match attempt {
                    Ok(ax) if crate::prove::standard(&ax) => {
                        record_proof("proved", None);
                        println!("prove: {theorem} (axioms: {})", ax.join(", "));
                        let order = crate::export::callee_first(proof_program, &rep);
                        proof = Some(crate::ledger::Proof {
                            kind: ledger::ProofKind::Total,
                            module: if certs {
                                format!("{out}.certs.lean")
                            } else {
                                out.clone()
                            },
                            theorem,
                            axioms: ax,
                            assumes,
                            functions: order
                                .iter()
                                .map(|n| (n.clone(), crate::export::callees_in(proof_program, n)))
                                .collect(),
                        });
                    }
                    Ok(ax) => {
                        let reason = format!("nonstandard axioms {}", ax.join(", "));
                        println!("prove: not proved: {reason}");
                        record_proof("failed", Some(reason));
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        record_proof("failed", Some(e));
                    }
                }
            } else {
                let reason = "a callee has no verified or declared linked contract";
                record_proof("blocked", Some(reason.into()));
                println!("prove: blocked ({reason})");
            }
        }
    }
    let proved = proof_attempt
        .as_ref()
        .is_some_and(|p| p["status"] == "proved");
    if let Some(out) = ledger_out {
        let j = finish_ledger(
            ledger::with_evidence(file, &ck, &rep, proof.as_ref(), &partial_proofs),
            target,
            rep.ok(),
            proof_attempt,
        );
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if let Some(out) = export_json {
        let j = crate::export::to_json_image(&prog, &ck, &rep, image.as_ref());
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if rep.ok() && (!prove || proved) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
