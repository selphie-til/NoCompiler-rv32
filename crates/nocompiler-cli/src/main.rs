//! The `nocompiler` command line. Verification: `safe` (memory safety of typed RISC-V
//! assembly, crates/nocompiler-typed), `equiv` (equivalence of two functions,
//! crates/nocompiler-rel), `verify` (both, proved in Lean 4) and `compile` (C, C++ or Rust source in,
//! crates/nocompiler-frontend). And the binary analysis
//! toolkit: `info`, `funcs`, `disasm`, `decompile`, `diff`, `xrefs`, `repl`, ...
//!
//! A thin client: it parses arguments, calls the libraries, and prints. Every
//! toolkit command takes `--json`, and the JSON is the same facts the text
//! shows.

// One unsafe block, in `map_file`: memory-mapping a file is inherently
// unsafe because another process can truncate it underneath us. Denied rather
// than forbidden so that one audited call can opt in with a written reason.
#![deny(unsafe_code)]

mod addr;
mod annotate;
mod batch;
mod budget;
mod json;
mod out;
mod patch;
mod print;
mod progress;
mod projects;
mod repl;
mod rv32;
mod safe_batch;
mod shell;
mod skeleton;
mod work;

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Args, CommandFactory, Parser, Subcommand};
use nocompiler_analysis::Options;
use nocompiler_core::{Addr, Arch, Caps};
use nocompiler_format::LoadOptions;

/// Exit codes, so a script can branch on the outcome.
mod exit {
    /// Everything worked.
    pub const OK: u8 = 0;
    /// The command ran but found nothing matching.
    pub const NOT_FOUND: u8 = 1;
    /// The arguments did not make sense. clap exits with this itself; the
    /// constant is here so the documented set is complete.
    pub const USAGE: u8 = 2;
    /// The file could not be read or parsed.
    pub const BAD_INPUT: u8 = 3;
}

#[derive(Parser)]
#[command(
    name = "nocompiler",
    version,
    about = "Check typed assembly and equivalence, request Lean proofs, and analyze binaries",
    long_about = "Verification: `safe` checks typed RV64 and AArch64 assembly, `equiv` checks \
                  equivalence and can request a Lean proof, and `verify` requests an RV64 \
                  replacement proof (docs/typed/cli.md). `compile` builds C, C++ or Rust source \
                  for RV64 and type-checks it (docs/typed/frontend.md).\n\n\
                  The binary analysis toolkit (docs/toolkit/): load a binary, recover functions, \
                  disassemble, decompile and diff, and report what was found and why. \
                  Nothing the toolkit computes is an input to a proof.\n\n\
                  Use COMMAND --help for command options."
)]
pub struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// Arguments shared by every command that opens a file.
#[derive(Args, Clone)]
pub struct Common {
    /// The binary to analyze.
    file: PathBuf,
    /// Emit JSON instead of text.
    #[arg(long, global = true)]
    json: bool,
    /// Threads for analysis. 0 or unset uses one per core.
    #[arg(long, global = true)]
    threads: Option<usize>,
    /// Load a headerless image at this base address.
    #[arg(long, value_parser = parse_u64)]
    base: Option<u64>,
    /// Architecture for a headerless image.
    #[arg(long)]
    arch: Option<String>,
    /// Skip the heuristic prologue scan, leaving only evidence-led discovery.
    #[arg(long)]
    no_scan: bool,
    /// Annotation log to use. Defaults to the binary's path plus `.nocompiler`.
    #[arg(long, global = true)]
    db: Option<PathBuf>,
    /// When to colour the output. Piped output is never coloured under `auto`.
    #[arg(long, global = true, value_name = "WHEN", default_value = "auto")]
    color: out::When,
    /// Do not page, even when a terminal is reading.
    #[arg(long, global = true)]
    no_pager: bool,
    /// Time budget for disasm/decompile after analysis, checked between functions or chunks.
    #[arg(long, global = true, value_name = "SECONDS", value_parser = budget::parse_seconds)]
    budget: Option<std::time::Duration>,
    /// Stop after this many items and report what was finished.
    #[arg(long, global = true, value_name = "N")]
    limit: Option<usize>,
    /// Show progress on stderr. Off when stderr is not a terminal.
    #[arg(long, global = true)]
    progress: bool,
}

#[derive(Subcommand)]
pub enum Command {
    /// Check typed assembly and request Lean safety proofs.
    Safe {
        #[command(subcommand)]
        command: SafeCommand,
    },
    /// Check equivalence and request Lean proofs for pairs of functions.
    Equiv {
        #[command(subcommand)]
        command: nocompiler_rel::cli::EquivCommand,
    },
    /// Request a kernel proof of RV64 replacement under the original typed contract.
    Verify(nocompiler_rel::prove::VerifyArgs),
    /// Build C, C++ or Rust source for RV64 and type-check it: `compile FILE.c --function f
    /// [-o DIR] [--prove]`, or `compile --bin NAME --function PATH` for a Cargo project.
    /// `compile --help` lists the options and the output directory.
    #[command(disable_help_flag = true)]
    Compile {
        #[arg(trailing_var_arg = true, allow_hyphen_values = true, num_args = 0..)]
        args: Vec<std::ffi::OsString>,
    },
    /// Inspect, disassemble, decompile, and compare binaries.
    Analyze {
        #[command(subcommand)]
        command: AnalysisCommand,
    },
    #[command(flatten)]
    LegacyAnalysis(AnalysisCommand),
    /// Save and reopen an analysis session.
    ///
    /// A project file names the binary by content as well as by path, so
    /// opening one against the wrong build says so rather than producing
    /// answers about bytes that are not there.
    Project {
        #[command(subcommand)]
        what: ProjectCommand,
    },
    /// Write a completion script for a shell.
    ///
    /// Generated from the command tree, so it cannot describe a command that
    /// does not exist.
    Completions {
        /// Which shell.
        shell: shell::Shell,
    },
    /// Write the manual page, in roff.
    Manpage,
}

#[derive(Subcommand)]
pub enum AnalysisCommand {
    /// Container, architecture, entry point, and what the loader noticed.
    Info(Common),
    /// Sections and their mapping.
    Sections(Common),
    /// Symbols the container names.
    Symbols {
        #[command(flatten)]
        common: Common,
        /// Only symbols whose name (raw or demangled) contains this, ignoring case.
        /// The list stops at 500 unless `--limit N` says otherwise (0: all); a cut
        /// list says how many were left out.
        #[arg(long, value_name = "SUBSTR")]
        filter: Option<String>,
    },
    /// Symbols needed from elsewhere.
    Imports(Common),
    /// Symbols offered to others.
    Exports(Common),
    /// Recovered functions, with the evidence for each.
    Funcs(Common),
    /// Disassemble a function, a range, or everything.
    ///
    /// A RISC-V binary is listed with its block/loop structure (the profile's
    /// structured form); any other binary gets the toolkit's disassembly.
    #[command(alias = "disas")]
    Disasm {
        #[command(flatten)]
        common: Common,
        /// A symbol name, an address, or `all`. Defaults to every function.
        #[arg(default_value = "all")]
        target: String,
        /// Show the raw encoding beside each instruction.
        #[arg(long)]
        bytes: bool,
    },
    /// References to or from an address.
    Xrefs {
        #[command(flatten)]
        common: Common,
        /// The address or symbol to ask about.
        target: String,
        /// Show what it points at rather than what points at it.
        #[arg(long)]
        from: bool,
    },
    /// Strings found in the image.
    Strings {
        #[command(flatten)]
        common: Common,
        /// Shortest run to report.
        #[arg(long, default_value_t = 4)]
        min: usize,
        /// Also scan executable memory, which is noisy.
        #[arg(long)]
        in_code: bool,
    },
    /// Counts: functions, blocks, instructions, references, strings.
    Stats(Common),
    /// Compare two builds and say which functions changed.
    ///
    /// Matching runs strongest evidence first: identical bytes, then the
    /// instruction shape, then names, then position in the call graph.
    /// Changed functions are reported most changed first, which is the order a
    /// patch diff is read in.
    Diff {
        #[command(flatten)]
        common: Common,
        /// The other build to compare against.
        other: PathBuf,
        /// Also list the pairs that did not change.
        #[arg(long)]
        all: bool,
    },
    /// Decompile a function to pseudo-C.
    ///
    /// The output says what the machine does in C's notation; it does not claim
    /// to be the source. Where the control flow does not fit a loop or a
    /// branch, a labelled goto appears rather than a shape that is not there,
    /// and the count is printed.
    Decompile {
        #[command(flatten)]
        common: Common,
        /// Address, symbol, or `all`.
        target: String,
    },
    /// Report what the pointers a function takes appear to point at.
    ///
    /// Inferred from the offsets the code touches through them, which is
    /// evidence rather than a declaration: it says what was seen, not what the
    /// type was.
    Shapes {
        #[command(flatten)]
        common: Common,
        /// Address, symbol, or `all`.
        target: String,
    },
    /// List virtual tables and the classes they belong to.
    Vtables {
        #[command(flatten)]
        common: Common,
    },
    /// Recover C++ classes, their hierarchy and their member functions.
    ///
    /// From the type information where the binary has it, and from the virtual
    /// tables alone where it does not. Every claim says what it rests on: a
    /// name read out of RTTI is proven, one inferred from what a function
    /// writes is not, and the two are never printed as each other.
    Classes {
        #[command(flatten)]
        common: Common,
        /// Also list member functions and what each one touches through
        /// `this`. This lifts every member function, which on a real C++
        /// library takes tens of seconds.
        #[arg(long)]
        members: bool,
    },
    /// Run a function in the interpreter.
    ///
    /// The same machine the lifter's semantics gate uses, which is measured
    /// against what real hardware does. Nothing escapes the process: memory is
    /// a copy, a system call stops the run, and a budget bounds it.
    Emulate {
        #[command(flatten)]
        common: Common,
        /// Address or symbol of the function to run.
        target: String,
        /// Integer arguments, in the calling convention's order.
        #[arg(value_parser = parse_u64)]
        args: Vec<u64>,
        /// How deep to follow calls.
        #[arg(long, default_value_t = 64)]
        depth: u32,
        /// How many IR operations to allow.
        ///
        /// Not `--budget`, which is global and counts seconds. Two options
        /// with one name and two types is a clap panic at parse time, which is
        /// what this was: `nocompiler emulate` could not be run at all.
        #[arg(long, default_value_t = 1 << 22)]
        steps: u64,
    },
    /// Ask a question about the program.
    ///
    /// `functions where insns > 100 and name ~ "crypt"`, and the same shape
    /// for strings, symbols, imports, exports, sections and xrefs.
    Query {
        #[command(flatten)]
        common: Common,
        /// The query.
        query: Vec<String>,
    },
    /// Build and apply function signatures.
    ///
    /// A signature identifies a function by what it is rather than where it
    /// is, so a library built from a binary with symbols names the same code
    /// in one without them.
    Sig {
        #[command(subcommand)]
        what: SigCommand,
        #[command(flatten)]
        common: Common,
    },
    /// Run several commands over one file and print one document.
    ///
    /// Each entry is an analysis command with the binary omitted. Commands
    /// run independently, with nested forms such as `sig create` supported.
    /// Batch, repl and raw byte extraction are unavailable inside a batch.
    Batch {
        #[command(flatten)]
        common: Common,
        /// A file of commands, one per line; `-` reads standard input.
        #[arg(short, long)]
        script: Option<PathBuf>,
        /// A command to run, repeatable.
        #[arg(short, long)]
        command: Vec<String>,
    },
    /// Record, preview and apply byte patches.
    ///
    /// An edit is anchored to the code around it, so a patch written against
    /// one build still lands on the right instruction in the next one. It
    /// carries the bytes it expects to find, and applies as a whole set or not
    /// at all.
    Patch {
        #[command(flatten)]
        common: Common,
        #[command(subcommand)]
        what: PatchCommand,
    },
    /// Report an overlay, section entropy, and what they suggest.
    ///
    /// Findings are observations with a strength, never a verdict: a section
    /// that is writable and executable is a fact, and what put it there is
    /// not. A packer is named only when a section carries that packer's own
    /// signature.
    Overlay {
        #[command(flatten)]
        common: Common,
    },
    /// List the members of an `ar` archive.
    ///
    /// An archive holds objects rather than being one, so it is not loaded:
    /// picking a member silently would make every later answer about bytes
    /// the caller did not choose.
    Archive {
        #[command(flatten)]
        common: Common,
        /// Also list the symbols each member defines.
        #[arg(long)]
        symbols: bool,
    },
    /// List the modules embedded in a Bun standalone executable.
    ///
    /// `bun build --compile` stores its scripts in a graph after the native
    /// image. The graph is source and bytecode, so it is listed rather than
    /// loaded, for the same reason an archive is.
    Bun {
        #[command(flatten)]
        common: Common,
        /// Write this module's bytes to standard output.
        ///
        /// A path as the graph spells it, a decimal index, or a unique
        /// suffix that starts on a `/`.
        #[arg(long, value_name = "MODULE")]
        extract: Option<String>,
        /// Which graph, when the file has more than one. 0 is the last,
        /// which is the one Bun reads.
        #[arg(long, value_name = "N", default_value_t = 0)]
        which: usize,
    },
    /// Open an interactive session.
    ///
    /// One analysis, many questions. The commands are the ones below, spelled
    /// the same way and without the file, so nothing has to be learned twice.
    /// Analyzing a large binary takes seconds, and a session that paid that
    /// per command would be unusable on exactly the binaries worth a session.
    Repl {
        #[command(flatten)]
        common: Common,
    },
    /// Read and write the annotation log (names, comments, types).
    ///
    /// The log is a text file git can merge: every assertion is one line keyed
    /// to a content anchor, so the work survives a rebuild and two analysts on
    /// separate branches merge without conflict markers.
    Notes {
        #[command(flatten)]
        common: Common,
        #[command(subcommand)]
        what: Annotation,
    },
}

/// What to do with a patch set.
#[derive(Subcommand)]
pub enum PatchCommand {
    /// Capture an edit from the binary as it is now.
    #[command(group = clap::ArgGroup::new("replacement").required(true).args(["bytes", "asm"]))]
    Record {
        /// Address or symbol to write at.
        target: String,
        /// The bytes to write, in hex.
        #[arg(long)]
        bytes: Option<String>,
        /// The instructions to write, assembled at the target address.
        ///
        /// Exclusive with `--bytes`: a patch whose two spellings disagree is
        /// one nobody can review.
        #[arg(long)]
        asm: Option<String>,
        /// Pad the edit to this many bytes with no-ops.
        ///
        /// An instruction that encodes shorter than the one it replaces leaves
        /// a hole, and the bytes after it are no longer the instructions they
        /// were.
        #[arg(long, value_name = "N")]
        pad_to: Option<usize>,
        /// Why.
        #[arg(long, default_value = "")]
        note: String,
        /// The patch set to add to, created when it does not exist.
        #[arg(short, long)]
        out: PathBuf,
    },
    /// List what a patch set says, without opening the binary.
    Show {
        /// The patch set.
        set: PathBuf,
    },
    /// Say where it would land and what it would overwrite.
    Preview {
        /// The patch set.
        set: PathBuf,
    },
    /// Write the patched binary.
    Apply {
        /// The patch set.
        set: PathBuf,
        /// Where to write. Defaults to refusing unless `--in-place`.
        #[arg(short, long)]
        out: Option<PathBuf>,
        /// Overwrite the binary itself.
        #[arg(long)]
        in_place: bool,
        /// Write even where an edit matched on its address alone.
        #[arg(long)]
        allow_address_only: bool,
    },
    /// Write the binary with the patch set taken back out.
    Revert {
        /// The patch set that was applied.
        set: PathBuf,
        /// Where to write.
        #[arg(short, long)]
        out: Option<PathBuf>,
        /// Overwrite the binary itself.
        #[arg(long)]
        in_place: bool,
        /// Refuse where an edit matched on its address alone.
        ///
        /// Off by default, because a patched binary no longer holds the bytes
        /// the anchor fingerprinted: that is what applying the patch did. The
        /// expected bytes still have to match, and they are the exact bytes
        /// the apply wrote.
        #[arg(long)]
        anchored_only: bool,
    },
    /// Write the set that undoes this one, without applying anything.
    Invert {
        /// The patch set.
        set: PathBuf,
        /// Where to write it.
        #[arg(short, long)]
        out: PathBuf,
    },
    /// Combine several sets into one.
    Merge {
        /// The sets, in the order they apply.
        sets: Vec<PathBuf>,
        /// Where to write the result.
        #[arg(short, long)]
        out: PathBuf,
    },
}

/// What to do with a project file.
#[derive(Subcommand)]
pub enum ProjectCommand {
    /// List all globally registered projects and their live task state.
    List {
        /// Emit versioned JSON.
        #[arg(long)]
        json: bool,
    },
    /// Copy an existing project and task history into the global directory.
    Import {
        /// Existing project file.
        project: PathBuf,
        /// Global project name.
        #[arg(long)]
        name: String,
        /// Base for legacy relative file references (default: manifest directory).
        #[arg(long)]
        base_dir: Option<PathBuf>,
    },
    /// Update the path of a moved binary, refusing different content.
    Relocate {
        /// Global name or project file.
        project: PathBuf,
        /// New binary path.
        binary: PathBuf,
    },
    /// Manage durable tasks shared by people and agents.
    Task {
        /// Global project name or project file.
        project: PathBuf,
        #[command(subcommand)]
        what: work::Command,
    },
    /// Write or read findings, notes and reports using the revisioned content store.
    Record {
        project: PathBuf,
        #[arg(value_parser = ["finding", "note", "report"])]
        kind: String,
        #[command(subcommand)]
        what: work::Command,
    },
    /// Record what it takes to reopen this session.
    New {
        /// The binary.
        binary: PathBuf,
        /// Explicit local file; omitted projects go into the global directory.
        #[arg(short, long, conflicts_with = "name")]
        out: Option<PathBuf>,
        /// Global name (defaults to the binary filename).
        #[arg(long)]
        name: Option<String>,
        /// An analysis option, as `key=value`. Repeatable.
        #[arg(long = "set")]
        settings: Vec<String>,
        /// The annotation log. Defaults to the binary's path plus `.nocompiler`.
        #[arg(long)]
        log: Option<PathBuf>,
    },
    /// Print a project file.
    Show {
        /// The project.
        project: PathBuf,
    },
    /// Say whether a binary is the one the project was made for.
    Verify {
        /// The project.
        project: PathBuf,
        /// The binary. Defaults to the path the project records.
        #[arg(long)]
        binary: Option<PathBuf>,
    },
    /// Attach a signature library, a patch set, or a log.
    Add {
        /// The project.
        project: PathBuf,
        /// A signature library. Repeatable.
        #[arg(long)]
        signatures: Vec<PathBuf>,
        /// A patch set. Repeatable.
        #[arg(long = "patch")]
        patches: Vec<PathBuf>,
        /// The annotation log.
        #[arg(long)]
        log: Option<PathBuf>,
    },
}

/// What to do with signatures.
#[derive(Subcommand)]
pub enum SigCommand {
    /// Write a signature for every named function.
    Create {
        /// Where to write them; standard output when absent.
        #[arg(short, long)]
        out: Option<PathBuf>,
    },
    /// Name what a signature library recognizes.
    Apply {
        /// The signature file.
        library: PathBuf,
    },
}

/// What to do to the annotation log.
#[derive(Subcommand)]
pub enum Annotation {
    /// Name a function or an address.
    Name {
        /// Address or symbol.
        target: String,
        /// The name. Omit to clear it.
        value: Option<String>,
    },
    /// Attach a comment.
    Comment {
        /// Address or symbol.
        target: String,
        /// The text. Omit to clear it.
        value: Option<String>,
    },
    /// Record a type or prototype.
    Type {
        /// Address or symbol.
        target: String,
        /// The type, as source text. Omit to clear it.
        value: Option<String>,
    },
    /// Show everything the log says about this binary.
    List,
    /// Take back the most recent assertion.
    Undo,
    /// Put back the most recently undone assertion.
    Redo,
}

impl Command {
    /// Colour and paging for this command, or `None` when its output is meant
    /// for a program rather than for a person.
    fn terminal_options(&self) -> Option<(out::When, bool)> {
        match self {
            // Both writers are redirected into a file the first time and
            // never read on screen.
            Command::Completions { .. }
            | Command::Manpage
            | Command::Safe { .. }
            | Command::Compile { .. }
            | Command::Equiv { .. }
            | Command::Verify(_) => None,
            Command::Project { .. } => Some((out::When::Auto, false)),
            Command::Analyze { command } | Command::LegacyAnalysis(command) => {
                let c = command.common();
                (!c.json && !matches!(command, AnalysisCommand::Batch { .. }))
                    .then_some((c.color, !c.no_pager))
            }
        }
    }

    fn analysis(&self) -> Option<&AnalysisCommand> {
        match self {
            Self::Analyze { command } | Self::LegacyAnalysis(command) => Some(command),
            _ => None,
        }
    }
}

impl AnalysisCommand {
    fn common(&self) -> &Common {
        match self {
            Self::Info(c)
            | Self::Sections(c)
            | Self::Imports(c)
            | Self::Exports(c)
            | Self::Funcs(c)
            | Self::Stats(c) => c,
            Self::Symbols { common, .. }
            | Self::Notes { common, .. }
            | Self::Batch { common, .. }
            | Self::Diff { common, .. }
            | Self::Vtables { common, .. }
            | Self::Classes { common, .. }
            | Self::Overlay { common, .. }
            | Self::Archive { common, .. }
            | Self::Bun { common, .. }
            | Self::Repl { common }
            | Self::Patch { common, .. }
            | Self::Emulate { common, .. }
            | Self::Query { common, .. }
            | Self::Sig { common, .. }
            | Self::Disasm { common, .. }
            | Self::Decompile { common, .. }
            | Self::Shapes { common, .. }
            | Self::Xrefs { common, .. }
            | Self::Strings { common, .. } => common,
        }
    }
}

#[derive(Subcommand)]
pub enum SafeCommand {
    /// Plan, check or prove RV32 firmware functions in closed batches.
    Batch(safe_batch::Args),
    /// Check the contracts of a typed assembly file.
    Check(nocompiler_typed::cli::CheckArgs),
    /// Check the contracts of a group of RV64 typed assembly files.
    Link(nocompiler_typed::cli::LinkArgs),
    /// Request kernel-checked safety theorems for selected functions.
    Prove(nocompiler_rel::kernel::Args),
    Skeleton(skeleton::cli::SkeletonArgs),
    Annotate(skeleton::cli::AnnotateArgs),
    VerifyText(skeleton::cli::VerifyArgs),
    Disasm(rv32::DisasmArgs),
}

impl SafeCommand {
    fn run(self) -> ExitCode {
        use skeleton::cli;
        ExitCode::from(match self {
            Self::Batch(args) => return safe_batch::run(args),
            Self::Check(args) => return nocompiler_typed::cli::check_file(args),
            Self::Link(args) => return nocompiler_typed::cli::link(args),
            Self::Prove(args) => return args.run(),
            Self::Skeleton(args) => cli::report("skeleton", cli::skeleton(args)),
            Self::Annotate(args) => cli::report("annotate", cli::annotate(args)),
            Self::VerifyText(args) => cli::report("verify-text", cli::verify_text(args)),
            Self::Disasm(args) => cli::report("disasm", rv32::disasm(args)),
        })
    }
}

/// `compile ARGS`: the source frontend (`nocompiler-frontend`), which defines the command line.
fn compile(args: &[std::ffi::OsString]) -> u8 {
    nocompiler_frontend::compile(args.to_vec())
}

fn parse_u64(s: &str) -> Result<u64, String> {
    addr::parse_number(s).ok_or_else(|| format!("{s:?} is not a number"))
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Command::Safe { command } => return command.run(),
        Command::Equiv { command } => return command.run(),
        Command::Compile { args } => return ExitCode::from(compile(&args)),
        Command::Verify(args) => return args.run(),
        _ => {}
    }
    let mut w = out::Out::new();
    // JSON is for a program, so it is never coloured and never paged whatever
    // the terminal is.
    if let Some(c) = cli.command.terminal_options() {
        w.attach_terminal(c.0, c.1);
    }
    let result = run(&cli, &mut w);
    // A reader that went away is the normal end of `... | head`, not a failure.
    let piped_out = !w.finish();
    match result {
        Ok(code) => ExitCode::from(if piped_out { exit::OK } else { code }),
        Err(e) => {
            eprintln!("nocompiler: {e}");
            ExitCode::from(exit::BAD_INPUT)
        }
    }
}

pub fn run(cli: &Cli, w: &mut out::Out) -> Result<u8, String> {
    // The two writers below have no input at all.
    match &cli.command {
        // A project names its own files; none of them is the binary the other
        // commands open up front.
        Command::Project { what } => return project(w, what),
        Command::Completions { shell } => {
            let script = shell::completions(&Cli::command(), *shell);
            for line in script.lines() {
                out::outln!(w, "{line}");
            }
            return Ok(exit::OK);
        }
        Command::Manpage => {
            let page = shell::manpage(&Cli::command());
            for line in page.lines() {
                out::outln!(w, "{line}");
            }
            return Ok(exit::OK);
        }
        _ => {}
    }
    let command = cli
        .command
        .analysis()
        .ok_or("expected an analysis command")?;
    let common = command.common();

    if let AnalysisCommand::Batch {
        script, command, ..
    } = command
    {
        return batch::run(w, common, script.as_deref(), command);
    }

    let file =
        std::fs::File::open(&common.file).map_err(|e| format!("{}: {e}", common.file.display()))?;
    // Memory-mapped: opening a 500 MB binary should not copy it.
    let data = map_file(&file).map_err(|e| format!("{}: {e}", common.file.display()))?;

    if let AnalysisCommand::Archive { common, symbols } = command {
        return print::archive(w, &data, *symbols, common.json);
    }
    // Same reason as an archive: the answer is about bytes the loader does
    // not map as code, and analyzing the native image first would spend
    // seconds to ignore them.
    if let AnalysisCommand::Bun {
        common,
        extract,
        which,
    } = command
    {
        return print::bun(w, &data, extract.as_deref(), *which, common.json);
    }

    let arch = match &common.arch {
        Some(a) => Some(
            a.parse::<Arch>()
                .map_err(|e| format!("{e}; try x86-64, aarch64, arm or x86"))?,
        ),
        None => None,
    };
    let load_opts = LoadOptions {
        caps: Caps::default(),
        base: common.base.map(Addr),
        arch,
        eh_frame: true,
        debug_info: true,
    };
    let mut object = nocompiler_format::load(&data, &load_opts).map_err(|e| e.to_string())?;
    // A position independent library writes zero wherever a pointer goes and
    // leaves a relocation saying what belongs there, so every virtual table
    // and every type-information pointer in a shared object reads as zeroes
    // until these are applied. Reading them as they sit does not fail, it
    // quietly answers "there is nothing here".
    nocompiler_api::apply_relative_relocations(&mut object);
    // A PE keeps its debug information in a separate file, so the loader,
    // which only sees bytes, cannot reach it. This is the first layer that
    // can.
    annotate::load_pdb(&mut object, &common.file);
    let object = object;

    // Commands that only need the container skip analysis entirely, which is
    // what makes `info` on a 500 MB binary instant.
    match command {
        AnalysisCommand::Info(c) => return print::info(w, &object, c.json),
        AnalysisCommand::Sections(c) => return print::sections(w, &object, c.json),
        AnalysisCommand::Symbols { common, filter } => {
            return print::symbols(
                w,
                &object,
                common.json,
                filter.as_deref(),
                common.limit.unwrap_or(500),
            );
        }
        AnalysisCommand::Imports(c) => return print::imports(w, &object, c.json),
        AnalysisCommand::Exports(c) => return print::exports(w, &object, c.json),
        AnalysisCommand::Overlay { common } => {
            return print::overlay(w, &object, &data, common.json);
        }
        _ => {}
    }

    let mut opts = Options {
        threads: common.threads,
        ..Options::default()
    };
    if common.no_scan {
        opts.scan_gaps = false;
    }
    if let AnalysisCommand::Strings { min, in_code, .. } = command {
        opts.string_opts.min_len = *min;
        opts.string_opts.in_code = *in_code;
        // Nothing else is needed for a string scan.
        opts.follow_calls = false;
        opts.scan_gaps = false;
        opts.xrefs = false;
    }
    if matches!(
        command,
        AnalysisCommand::Funcs(_) | AnalysisCommand::Stats(_)
    ) {
        opts.strings = matches!(command, AnalysisCommand::Stats(_));
    }
    if matches!(
        command,
        AnalysisCommand::Notes { .. } | AnalysisCommand::Diff { .. }
    ) {
        opts.strings = false;
        opts.xrefs = false;
    }

    let program = nocompiler_analysis::analyze(object, &opts);

    let mut program = program;
    if let AnalysisCommand::Repl { common } = command {
        return repl::run(w, cli, common, &mut program, &data);
    }
    dispatch(cli, w, &mut program, &data, &load_opts, &opts)
}

/// Run one command against a program that is already analyzed.
///
/// Split out so the interactive session can answer a hundred commands from one
/// analysis. Everything before this point reads and analyzes the file, which on
/// a large binary is seconds and would be paid per line otherwise.
pub fn dispatch(
    cli: &Cli,
    w: &mut out::Out,
    program: &mut nocompiler_analysis::Program,
    data: &[u8],
    load_opts: &LoadOptions,
    opts: &Options,
) -> Result<u8, String> {
    let command = cli
        .command
        .analysis()
        .ok_or("expected an analysis command")?;
    let common = command.common();

    // Names from the log override what the container said, because the point
    // of writing one down was to overrule the engine.
    let db = common
        .db
        .clone()
        .unwrap_or_else(|| annotate::default_path(&common.file));
    let mut comments = std::collections::BTreeMap::new();
    let mut declared = std::collections::BTreeMap::new();
    if !matches!(command, AnalysisCommand::Notes { .. }) {
        for (at, name, _) in annotate::names(program, &db) {
            if let Some(f) = program.functions.get_mut(&at) {
                f.name = Some(name);
            }
        }
        comments = annotate::comments(program, &db);
        declared = annotate::declarations(program, &db);
    }

    // These need only the container, and a session reaches them through here
    // as well, so they are answered in the same place rather than twice.
    match command {
        AnalysisCommand::Info(c) => return print::info(w, &program.object, c.json),
        AnalysisCommand::Sections(c) => return print::sections(w, &program.object, c.json),
        AnalysisCommand::Symbols { common, filter } => {
            return print::symbols(
                w,
                &program.object,
                common.json,
                filter.as_deref(),
                common.limit.unwrap_or(500),
            );
        }
        AnalysisCommand::Imports(c) => return print::imports(w, &program.object, c.json),
        AnalysisCommand::Exports(c) => return print::exports(w, &program.object, c.json),
        AnalysisCommand::Overlay { common } => {
            return print::overlay(w, &program.object, data, common.json);
        }
        AnalysisCommand::Bun {
            common,
            extract,
            which,
        } => return print::bun(w, data, extract.as_deref(), *which, common.json),
        _ => {}
    }

    match command {
        AnalysisCommand::Funcs(c) => print::funcs(w, program, c.json),
        AnalysisCommand::Stats(c) => print::stats(w, program, c.json),
        AnalysisCommand::Strings { common, .. } => print::strings(w, program, common.json),
        AnalysisCommand::Disasm {
            common,
            target,
            bytes,
        } => print::disas(
            w,
            program,
            target,
            *bytes,
            common.json,
            print::Limits {
                budget: budget::Budget::new(common.budget, common.limit),
                progress: common.progress,
                declared: &declared,
                comments: &comments,
            },
        ),
        AnalysisCommand::Decompile { common, target } => print::decompile(
            w,
            program,
            target,
            common.json,
            print::Limits {
                budget: budget::Budget::new(common.budget, common.limit),
                progress: common.progress,
                declared: &declared,
                comments: &comments,
            },
        ),
        AnalysisCommand::Shapes { common, target } => {
            print::shapes(w, program, target, common.json)
        }
        AnalysisCommand::Emulate {
            common,
            target,
            args,
            depth,
            steps,
        } => print::emulate(w, program, target, args, *depth, *steps, common.json),
        AnalysisCommand::Vtables { common } => print::vtables(w, program, common.json),
        AnalysisCommand::Classes { common, members } => {
            print::classes(w, program, *members, common.json)
        }
        AnalysisCommand::Query { common, query } => {
            print::query(w, program, &query.join(" "), common.json)
        }
        AnalysisCommand::Patch { what, common } => {
            let subject = patch::Subject {
                program,
                file: data,
                binary: &common.file,
            };
            match what {
                PatchCommand::Record {
                    target,
                    bytes,
                    asm,
                    pad_to,
                    note,
                    out,
                } => patch::record(
                    w,
                    &subject,
                    target,
                    patch::Replacement {
                        source: match (bytes, asm) {
                            (Some(b), _) => patch::Source::Bytes(patch::hex(b)?),
                            (_, Some(a)) => patch::Source::Asm(a),
                            _ => unreachable!("the argument group requires one"),
                        },
                        pad_to: *pad_to,
                    },
                    &whoami(),
                    note,
                    out,
                ),
                PatchCommand::Show { set } => patch::show(w, &patch::read(set)?),
                PatchCommand::Preview { set } => patch::preview(w, &subject, &patch::read(set)?),
                PatchCommand::Apply {
                    set,
                    out,
                    in_place,
                    allow_address_only,
                } => patch::apply(
                    w,
                    &subject,
                    &patch::read(set)?,
                    out.as_deref(),
                    *in_place,
                    *allow_address_only,
                ),
                PatchCommand::Revert {
                    set,
                    out,
                    in_place,
                    anchored_only,
                } => patch::apply(
                    w,
                    &subject,
                    &patch::read(set)?.revert(),
                    out.as_deref(),
                    *in_place,
                    !*anchored_only,
                ),
                PatchCommand::Invert { set, out } => patch::invert(w, &patch::read(set)?, out),
                PatchCommand::Merge { sets, out } => patch::merge(w, sets, out),
            }
        }
        AnalysisCommand::Sig { what, common } => match what {
            SigCommand::Create { out } => {
                let library = nocompiler_api::collect_signatures(
                    program,
                    &common
                        .file
                        .file_name()
                        .unwrap_or_default()
                        .to_string_lossy(),
                );
                match out {
                    Some(path) => {
                        std::fs::write(path, library.to_text())
                            .map_err(|e| format!("{}: {e}", path.display()))?;
                        eprintln!("{} signature(s) written", library.len());
                        Ok(exit::OK)
                    }
                    None => {
                        for line in library.to_text().lines() {
                            out::outln!(w, "{line}");
                        }
                        Ok(exit::OK)
                    }
                }
            }
            SigCommand::Apply { library } => {
                let text = std::fs::read_to_string(library)
                    .map_err(|e| format!("{}: {e}", library.display()))?;
                let library = nocompiler_db::signature::Library::from_text(&text);
                print::identified(w, program, &library, common.json)
            }
        },
        AnalysisCommand::Xrefs {
            common,
            target,
            from,
        } => print::xrefs(w, program, target, *from, common.json),
        AnalysisCommand::Diff { common, other, all } => {
            let other_data = std::fs::File::open(other)
                .and_then(|f| map_file(&f))
                .map_err(|e| format!("{}: {e}", other.display()))?;
            let other_obj =
                nocompiler_format::load(&other_data, load_opts).map_err(|e| e.to_string())?;
            let other_prog = nocompiler_analysis::analyze(other_obj, opts);
            print::diff(w, program, &other_prog, *all, common.json)
        }
        AnalysisCommand::Notes { what, common } => {
            let who = whoami();
            match what {
                Annotation::Name { target, value } => annotate::set(
                    w,
                    program,
                    &db,
                    nocompiler_db::Field::Name,
                    target,
                    value.clone(),
                    &who,
                ),
                Annotation::Comment { target, value } => annotate::set(
                    w,
                    program,
                    &db,
                    nocompiler_db::Field::Comment,
                    target,
                    value.clone(),
                    &who,
                ),
                Annotation::Type { target, value } => annotate::set(
                    w,
                    program,
                    &db,
                    nocompiler_db::Field::Type,
                    target,
                    value.clone(),
                    &who,
                ),
                Annotation::List => annotate::list(w, program, &db, common.json),
                Annotation::Undo => annotate::step(w, &db, false),
                Annotation::Redo => annotate::step(w, &db, true),
            }
        }
        _ => unreachable!("handled above"),
    }
}

/// The project commands, which open the files they name and nothing else.
fn project(w: &mut out::Out, what: &ProjectCommand) -> Result<u8, String> {
    match what {
        ProjectCommand::List { json } => projects::list(w, *json),
        ProjectCommand::Import {
            project,
            name,
            base_dir,
        } => projects::import(w, project, name, base_dir.as_deref()),
        ProjectCommand::Relocate { project, binary } => {
            projects::relocate(w, &projects::resolve(project)?, binary)
        }
        ProjectCommand::Task { project, what } => {
            let project = projects::resolve(project)?;
            patch::project_read(&project)?;
            work::run(w, &project, what)
        }
        ProjectCommand::Record {
            project,
            kind,
            what,
        } => {
            let project = projects::resolve(project)?;
            patch::project_read(&project)?;
            work::run_store(
                w,
                nocompiler_db::work::Store::new(nocompiler_db::work::beside(&project).join(kind)),
                what,
            )
        }
        ProjectCommand::New {
            binary,
            out,
            name,
            settings,
            log,
        } => {
            let file =
                std::fs::File::open(binary).map_err(|e| format!("{}: {e}", binary.display()))?;
            let data = map_file(&file).map_err(|e| format!("{}: {e}", binary.display()))?;
            let object = nocompiler_format::load(&data, &LoadOptions::default())
                .map_err(|e| format!("{}: {e}", binary.display()))?;
            if let Some(out) = out {
                patch::project_new(w, binary, &object, &data, settings, log.as_deref(), out)
            } else {
                let project =
                    patch::make_project(binary, &object, &data, settings, log.as_deref())?;
                let name = name
                    .clone()
                    .unwrap_or_else(|| nocompiler_db::registry::default_name(binary));
                projects::create(w, &name, &project)
            }
        }
        ProjectCommand::Show { project } => {
            patch::project_show(w, &patch::project_read(&projects::resolve(project)?)?)
        }
        ProjectCommand::Verify { project, binary } => {
            let proj = patch::project_read(&projects::resolve(project)?)?;
            let path = binary
                .clone()
                .unwrap_or_else(|| PathBuf::from(&proj.binary.path));
            let file =
                std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let data = map_file(&file).map_err(|e| format!("{}: {e}", path.display()))?;
            patch::project_verify(w, &proj, &path, &data)
        }
        ProjectCommand::Add {
            project,
            signatures,
            patches,
            log,
        } => patch::project_add(
            w,
            &projects::resolve(project)?,
            signatures,
            patches,
            log.as_deref(),
        ),
    }
}

/// Who to record as the author of an assertion.
///
/// The environment, then the OS user, then a placeholder. Never a hostname or
/// anything else that would leak more than a name into a file meant for a pull
/// request.
fn whoami() -> String {
    std::env::var("NOCOMPILER_AUTHOR")
        .or_else(|_| std::env::var("USER"))
        .or_else(|_| std::env::var("USERNAME"))
        .unwrap_or_else(|_| "unknown".to_string())
}

/// Map the file read-only, so opening a 500 MB binary does not copy it.
///
/// The obligation is that nothing truncates the file while the mapping lives.
/// Nothing here writes to it, and the mapping is dropped when the command
/// ends; a truncation racing the read is a corrupted read, which the loaders
/// already treat as ordinary hostile input.
#[allow(unsafe_code)]
fn map_file(file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
    unsafe { memmap2::Mmap::map(file) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every subcommand's parser is well formed.
    ///
    /// `clap` builds the parser at run time, so a definition that contradicts
    /// itself is not a compile error: it is a panic the first time someone
    /// runs the subcommand that contains it. `emulate` had one for its whole
    /// life -- a global `--budget` counting seconds and a subcommand
    /// `--budget` counting IR operations, two types under one name -- and
    /// `nocompiler emulate` could not be run at all. Nothing noticed, because
    /// nothing ever built the parser outside of running the program.
    ///
    /// `debug_assert` is clap's own consistency check, and it is the same one
    /// that panics at parse time. Running it here turns "the first user to try
    /// this subcommand" into "the test run".
    #[test]
    fn the_command_tree_is_consistent() {
        Cli::command().debug_assert();
    }

    /// No subcommand names an option the global set already owns.
    ///
    /// The check above catches a redefinition with a different type, which is
    /// the panic that happened. It does not catch one with the *same* type:
    /// that parses, and quietly gives the subcommand's copy, so the same flag
    /// before and after the subcommand would mean two things with no error
    /// anywhere. A name is either global or it is not.
    #[test]
    fn no_subcommand_shadows_a_global_option() {
        let cli = Cli::command();
        // The global options live on `Common`, which is flattened into every
        // subcommand rather than declared on the root, so that is where they
        // are visible.
        let globals: std::collections::BTreeSet<String> = cli
            .get_subcommands()
            .flat_map(|s| s.get_arguments())
            .filter(|a| a.is_global_set())
            .map(|a| a.get_id().to_string())
            .collect();
        assert!(!globals.is_empty(), "no global options were found at all");

        let mut clashes = Vec::new();
        for sub in cli.get_subcommands() {
            for arg in sub.get_arguments() {
                let id = arg.get_id().to_string();
                if !arg.is_global_set() && globals.contains(&id) {
                    clashes.push(format!("{} --{id}", sub.get_name()));
                }
            }
        }
        assert!(
            clashes.is_empty(),
            "these subcommands redefine a global option: {}",
            clashes.join(", ")
        );
    }
}
