//! The command lines of `nocompiler safe skeleton | annotate | verify-text`.
//!
//! Exit codes as for `safe check`: 0 ok; 1 `verify-text` found a difference; 2 bad usage;
//! 3 bad input (an unreadable or malformed file, a symbol the object lacks, an instruction
//! or relocation the skeleton cannot write, a spec label the skeleton lacks).

use super::{Isa, annotate, elf, verify};
use clap::Args;
use std::path::{Path, PathBuf};

const OK: u8 = 0;
const FAILED: u8 = 1;
const BAD_INPUT: u8 = 3;

#[derive(Args)]
#[command(
    about = "Write one function of a relocatable object as assembly that re-assembles to the same bytes",
    long_about = "Write one function of a relocatable object (.o) as assembly text that clang \
re-assembles to the same bytes and relocations: branch targets become labels; calls, jumps and \
address formation are written with their symbols (RISC-V CALL, BRANCH, JAL, PCREL_HI20/LO12; \
AArch64 CALL26, JUMP26, ADR_PREL_PG_HI21, *_ABS_LO12_NC); the local data sections the function \
refers to are copied after it. Every instruction line ends in `# <offset>: <word>` (RISC-V) or \
`// <offset>: <word>` (AArch64), so the text is tied to the binary. Add annotations with \
`nocompiler safe annotate`, check the result with `nocompiler safe verify-text`.\n\n\
Exit codes: 0 ok; 2 bad usage; 3 bad input (no such symbol, an instruction or relocation the \
skeleton cannot write)."
)]
pub struct SkeletonArgs {
    /// The relocatable object, as the compiler wrote it (with -ffunction-sections).
    object: PathBuf,
    /// The function's symbol.
    #[arg(long, value_name = "SYM")]
    function: String,
    /// The instruction set (default: the object's e_machine).
    #[arg(long, value_name = "ARCH", value_parser = ["riscv64", "aarch64", "riscv32"])]
    target: Option<String>,
    /// Write to FILE instead of stdout.
    #[arg(short = 'o', long, value_name = "FILE")]
    output: Option<PathBuf>,
}

#[derive(Args)]
#[command(
    about = "Insert `#:` annotation lines into a skeleton from a spec file",
    long_about = "Insert annotation lines into a skeleton from a spec file. The spec's lines \
before its first block are a header, put before the skeleton's first line (`[header]` may start \
it explicitly); `[at LABEL]` starts the lines put right after that label of the skeleton, each \
indented by a tab. Blank lines are dropped; the skeleton's lines are copied unchanged.\n\n\
Exit codes: 0 ok; 2 bad usage; 3 bad input (a label the skeleton lacks, two blocks for a label)."
)]
pub struct AnnotateArgs {
    /// The skeleton (`nocompiler safe skeleton`).
    skeleton: PathBuf,
    /// The spec file (`.ann`).
    spec: PathBuf,
    /// Write to FILE instead of stdout.
    #[arg(short = 'o', long, value_name = "FILE")]
    output: Option<PathBuf>,
}

#[derive(Args)]
#[command(
    about = "Check that an annotated file is exactly a function of an object",
    long_about = "Check that an annotated assembly file is exactly a function of a relocatable \
object, with annotations added: the file is the skeleton plus lines starting with `#` (or, with \
--ann, exactly `annotate(skeleton, SPEC)`); clang assembles it to the object's bytes for the \
function, with the same relocations (offset, type, symbol) and the same data sections; and every \
`<offset>: <word>` comment is the object's word there. Each difference is printed like a \
`safe check` rejection, `FILE:LINE: [rule] message`, with the rules text-skeleton, \
text-assemble, text-bytes, text-reloc, text-data and text-encoding.\n\n\
Exit codes: 0 the file is the function; 1 it differs; 2 bad usage; 3 bad input."
)]
pub struct VerifyArgs {
    /// The annotated assembly file.
    file: PathBuf,
    /// The relocatable object it was made from.
    object: PathBuf,
    /// The function's symbol (default: the file's first `.globl`).
    #[arg(long, value_name = "SYM")]
    function: Option<String>,
    /// The spec the file was annotated from: the file must be exactly the annotated skeleton.
    #[arg(long, value_name = "SPEC")]
    ann: Option<PathBuf>,
    /// The instruction set (default: the object's e_machine).
    #[arg(long, value_name = "ARCH", value_parser = ["riscv64", "aarch64", "riscv32"])]
    target: Option<String>,
    /// Print the result and differences as JSON.
    #[arg(long)]
    json: bool,
}

type Failure = (u8, String);

fn read(path: &Path) -> Result<Vec<u8>, Failure> {
    std::fs::read(path).map_err(|e| (BAD_INPUT, format!("{}: {e}", path.display())))
}
fn read_text(path: &Path) -> Result<String, Failure> {
    String::from_utf8(read(path)?)
        .map_err(|_| (BAD_INPUT, format!("{}: not UTF-8 text", path.display())))
}
fn write(output: Option<&Path>, text: &str) -> Result<(), Failure> {
    match output {
        Some(path) => {
            std::fs::write(path, text).map_err(|e| (BAD_INPUT, format!("{}: {e}", path.display())))
        }
        None => {
            print!("{text}");
            Ok(())
        }
    }
}

/// A target with no checker yet (`riscv32`), asked for with `--target` or read off the object's
/// header (an ELF32 file, which this ELF64 reader would otherwise report as malformed).
fn refuse_unsupported(target: Option<&str>, bytes: &[u8]) -> Result<(), Failure> {
    let asked = target.and_then(nocompiler_typed::target::Target::parse);
    let found = nocompiler_typed::target::Target::of_elf(bytes);
    match [asked, found]
        .into_iter()
        .flatten()
        .find_map(|t| t.unsupported())
    {
        Some(message) => Err((BAD_INPUT, message.into())),
        None => Ok(()),
    }
}

fn isa_of(target: Option<&str>, obj: &elf::Object, path: &Path) -> Result<Isa, Failure> {
    let actual = Isa::of_machine(obj.machine).ok_or_else(|| {
        (
            BAD_INPUT,
            format!(
                "{}: unsupported ELF machine {}",
                path.display(),
                obj.machine
            ),
        )
    })?;
    if let Some(expected) = target.and_then(Isa::parse)
        && expected != actual
    {
        return Err((
            BAD_INPUT,
            format!(
                "{}: expected {}, found {}",
                path.display(),
                expected.name(),
                actual.name()
            ),
        ));
    }
    Ok(actual)
}

pub fn skeleton(a: SkeletonArgs) -> Result<u8, Failure> {
    let bytes = read(&a.object)?;
    refuse_unsupported(a.target.as_deref(), &bytes)?;
    let obj = elf::Object::parse(&bytes)
        .map_err(|e| (BAD_INPUT, format!("{}: {e}", a.object.display())))?;
    let isa = isa_of(a.target.as_deref(), &obj, &a.object)?;
    let text = super::skeleton(&obj, &a.function, isa)
        .map_err(|e| (BAD_INPUT, format!("{}: {e}", a.object.display())))?;
    write(a.output.as_deref(), &text)?;
    Ok(OK)
}

pub fn annotate(a: AnnotateArgs) -> Result<u8, Failure> {
    let skeleton = read_text(&a.skeleton)?;
    let spec = read_text(&a.spec)?;
    match annotate::annotate(&skeleton, &spec) {
        Ok(text) => {
            write(a.output.as_deref(), &text)?;
            Ok(OK)
        }
        Err(errors) => {
            for e in &errors {
                eprintln!("{}:{}: [spec] {}", a.spec.display(), e.line, e.msg);
            }
            Ok(BAD_INPUT)
        }
    }
}

/// The first `.globl NAME` of an assembly file.
fn first_global(text: &str) -> Option<String> {
    text.lines().find_map(|l| {
        let rest = l.trim().strip_prefix(".globl")?;
        rest.starts_with(char::is_whitespace)
            .then(|| rest.trim().to_owned())
    })
}

pub fn verify_text(a: VerifyArgs) -> Result<u8, Failure> {
    let text = read_text(&a.file)?;
    let bytes = read(&a.object)?;
    refuse_unsupported(a.target.as_deref(), &bytes)?;
    let obj = elf::Object::parse(&bytes)
        .map_err(|e| (BAD_INPUT, format!("{}: {e}", a.object.display())))?;
    let isa = isa_of(a.target.as_deref(), &obj, &a.object)?;
    let sym = match a.function.clone().or_else(|| first_global(&text)) {
        Some(s) => s,
        None => {
            return Err((
                BAD_INPUT,
                format!("{}: no `.globl`; give --function SYM", a.file.display()),
            ));
        }
    };
    let spec = a.ann.as_deref().map(read_text).transpose()?;
    let found = verify::verify(&a.file, &text, &obj, &sym, isa, spec.as_deref())
        .map_err(|e| (BAD_INPUT, format!("{}: {e}", a.object.display())))?;
    let file = a.file.display();
    let matches = found.is_empty();
    if a.json {
        println!(
            "{}",
            serde_json::json!({
                "schema_version": 1,
                "status": if matches { "matches" } else { "differs" },
                "target": isa.name(),
                "file": a.file,
                "object": a.object,
                "function": sym,
                "differences": found.iter().map(|f| serde_json::json!({
                    "line": f.line, "rule": f.rule, "message": f.msg,
                })).collect::<Vec<_>>(),
            })
        );
    } else {
        for f in &found {
            println!("{file}:{}: [{}] {}", f.line, f.rule, f.msg);
        }
        if matches {
            let f = super::function(&obj, &sym).map_err(|e| (BAD_INPUT, e))?;
            println!(
                "{sym}: text matches the object ({} bytes, {} relocations)",
                f.bytes.len(),
                f.relocs
                    .iter()
                    .filter(|r| !(obj.machine == elf::EM_RISCV && r.ty == 51))
                    .count()
            );
        } else {
            println!("{sym}: TEXT DIFFERS from {}", a.object.display());
        }
    }
    Ok(if matches { OK } else { FAILED })
}

pub fn report(name: &str, result: Result<u8, Failure>) -> u8 {
    match result {
        Ok(code) => code,
        Err((code, msg)) => {
            eprintln!("nocompiler safe {name}: {msg}");
            code
        }
    }
}
