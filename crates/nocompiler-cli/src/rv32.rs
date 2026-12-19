//! `nocompiler safe disasm`: the instructions of one function of an RV32 ELF32 file (an ESP-IDF
//! firmware image or a relocatable object), as the RV32 model reads them.
//!
//! This reads and prints. It checks nothing and proves nothing: the RV32 checker is
//! `safe check ELF --function SYM --ann FILE` (nocompiler-typed, `rv32/`) and its Lean proof is
//! `safe prove` with the same arguments. The code comes from `nocompiler_rv::rv32_elf::function`,
//! the same bytes the Lean `NoCompiler.RV32.Code` holds, and each instruction is decoded by the
//! decoder that mirrors `lean/NoCompiler/RV32`.

use clap::Args;
use nocompiler_rv::rv32_elf;
use std::path::PathBuf;

const FAILED: u8 = 1;
const BAD_INPUT: u8 = 3;

type Failure = (u8, String);

#[derive(Args)]
#[command(
    about = "Print the instructions of one RV32 function of an ELF32 file (no checking)",
    long_about = "Print the instructions of one function of an RV32 ELF32 file: an ESP-IDF \
firmware image (code in sections such as .flash.text) or a relocatable object. One line per \
instruction: address, length in bytes (2 or 4), the encoding, and the instruction in the \
no-aliases syntax, with branch and jump targets as absolute addresses. A compressed instruction \
is shown as the 32-bit instruction it expands to. With --lean the Lean term for the function's \
bytes (`NoCompiler.RV32.Code`) follows.\n\n\
This only reads: `safe check ELF --function SYM --ann FILE` checks the function, and the Lean \
proof is `safe prove ELF --function SYM --ann FILE`.\n\n\
Exit codes: 0 ok; 2 bad usage; 3 bad input (not an RV32 ELF32 file, no such function); 1 an \
instruction outside RV32IMC (the lines before it are printed)."
)]
pub struct DisasmArgs {
    /// The ELF32 file.
    file: PathBuf,
    /// The function's symbol.
    #[arg(long, value_name = "SYM")]
    function: String,
    /// The instruction set; only riscv32 is read here.
    #[arg(long, value_name = "ARCH", value_parser = ["riscv32"])]
    target: Option<String>,
    /// Also print the Lean `Code` term for the function's bytes.
    #[arg(long)]
    lean: bool,
}

pub fn disasm(a: DisasmArgs) -> Result<u8, Failure> {
    let path = a.file.display();
    let bytes = std::fs::read(&a.file).map_err(|e| (BAD_INPUT, format!("{path}: {e}")))?;
    let code = rv32_elf::function(&bytes, &a.function)
        .map_err(|e| (BAD_INPUT, format!("{path}: {}: {e}", a.function)))?;
    println!(
        "{}: {:#010x}, {} bytes",
        a.function,
        code.base,
        code.halves.len() * 2
    );
    let mut bad = None;
    for (pc, decoded) in code.instructions() {
        let at = ((pc - code.base) / 2) as usize;
        match decoded {
            Some(d) => {
                let encoding = match d.len {
                    2 => format!("{:04x}", code.halves[at]),
                    _ => format!(
                        "{:08x}",
                        u32::from(code.halves[at + 1]) << 16 | u32::from(code.halves[at])
                    ),
                };
                println!("{pc:#010x}  {}  {encoding:<8}  {}", d.len, d.instr.asm(pc));
            }
            None => {
                println!(
                    "{pc:#010x}  ?  {:04x}      (not in the RV32IMC profile)",
                    code.halves[at]
                );
                bad = Some(pc);
            }
        }
    }
    if a.lean {
        println!("{}", code.lean());
    }
    match bad {
        None => Ok(0),
        Some(pc) => Err((
            FAILED,
            format!(
                "{}: {pc:#x} is not an RV32IMC instruction; the listing stops there",
                a.function
            ),
        )),
    }
}
