//! The RV32IMC Lean semantics (`lean/NoCompiler/RV32/{Machine,Run}.lean`) against qemu-riscv32.
//!
//! Random programs over the whole RV32IMC profile, compressed forms included
//! (`tests/rv32gen`), are assembled with clang, linked at a fixed address with ld.lld and run
//! under qemu-riscv32 (user mode). The same bytes are run by the executable Lean semantics
//! (`NoCompiler.RV32.run`, driven by `scripts/rv32/Sim.lean`, all programs in one `lake`
//! process). Each program ends by storing all 32 registers to a save area and ECALLing
//! `write`; qemu writes the scratch buffer and the save area to stdout, Lean stops at that
//! ECALL (not in the profile) and its memory is read at the same place. The two must be
//! identical.
//!
//! The CSR instructions (unit U19a) decode but are not compared: qemu-riscv32's user mode
//! runs no M-mode CSR, so the generator emits none, and the corpus check below fails if a
//! program has one. Their semantics are checked by reading only (docs/isa/trust.md, and the
//! examples in lean/TypedTests/RV32.lean).
//!
//! What runs where:
//!   * `generated_programs_*`, `lean_*`: need clang (and lake); no linker or emulator. These
//!     check the generator (every program assembles without relocations, decodes with the Rust
//!     decoder up to the ECALL, contains compressed instructions, and the corpus reaches every
//!     instruction form), that Lean runs every program to the dump and gives hand-computed
//!     results, and that Lean has no step at an ECALL, an all-zero parcel or a misaligned
//!     access.
//!   * `qemu_*`: also need ld.lld and qemu-riscv32; they compare Lean with qemu.
//!
//! A missing tool fails the test when NOCOMPILER_REQUIRE_RV32_ORACLES=1 and otherwise prints
//! `SKIPPED rv32 ...` and passes. CLANG, LD_LLD, QEMU_RISCV32 and LAKE name the tools.
//! NOCOMPILER_SEM_PROGRAMS sets the number of random programs (default 48).

mod common;
mod rv32gen;

use common::*;
use nocompiler_rv::elf::Elf;
use nocompiler_rv::rv32::decode_c;
use nocompiler_rv::rv32_elf::Code;
use rv32gen::{BUF, DUMP, SCRATCH, TEXT_BASE, program};
use std::collections::BTreeSet;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const FUEL: u64 = 100_000;

fn programs() -> u64 {
    std::env::var("NOCOMPILER_SEM_PROGRAMS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(48)
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("nocompiler-rv32-sem-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn clang_or_skip(test: &str) -> Option<String> {
    let c = tool(
        "CLANG",
        &[
            "clang",
            "clang-20",
            "clang-19",
            "clang-18",
            "/opt/homebrew/opt/llvm/bin/clang",
        ],
    );
    if c.is_none() {
        rv32_missing(test, "clang (set CLANG)");
    }
    c
}

/// clang, ld.lld, qemu-riscv32 and lake, or `None` after `rv32_missing`.
fn emulator_tools_or_skip(test: &str) -> Option<(String, String, String, String)> {
    let clang = clang_or_skip(test)?;
    let lake = lake_or_skip(test)?;
    let Some(lld) = tool("LD_LLD", &["ld.lld", "ld.lld-20", "ld.lld-19", "ld.lld-18"]) else {
        rv32_missing(test, "ld.lld (set LD_LLD)");
        return None;
    };
    let Some(qemu) = tool("QEMU_RISCV32", &["qemu-riscv32", "qemu-riscv32-static"]) else {
        rv32_missing(test, "qemu-riscv32 (set QEMU_RISCV32)");
        return None;
    };
    Some((clang, lld, qemu, lake))
}

// --- Assembling, linking, decoding ------------------------------------------

struct Obj {
    path: PathBuf,
    text: Vec<u8>,
    data: Vec<u8>,
}

impl Obj {
    fn code(&self) -> Code {
        Code {
            base: TEXT_BASE,
            halves: self
                .text
                .chunks_exact(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect(),
        }
    }
}

/// Assembles `asm` as RV32IMC. The object must have no relocations: its bytes are then what
/// runs, wherever the text is linked, as long as it is at `TEXT_BASE` (`auipc` is the one
/// instruction that depends on it).
fn assemble(clang: &str, dir: &Path, name: &str, asm: &str) -> Obj {
    let src = dir.join(format!("{name}.s"));
    let path = dir.join(format!("{name}.o"));
    std::fs::write(&src, asm).unwrap();
    let out = Command::new(clang)
        .args([
            "--target=riscv32-unknown-elf",
            "-march=rv32imc",
            "-mabi=ilp32",
            "-mno-relax",
            "-c",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "clang failed on {}:\n{}",
        src.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = std::fs::read(&path).unwrap();
    let elf = Elf::parse(&bytes).unwrap();
    let relocs: Vec<&str> = elf
        .sections
        .iter()
        .filter(|s| s.name.starts_with(".rel"))
        .map(|s| s.name.as_str())
        .collect();
    assert!(
        relocs.is_empty(),
        "{} has relocations {relocs:?}; the generated code must not need a linker to be run",
        path.display()
    );
    let text = elf.bytes(elf.section(".text").expect(".text")).to_vec();
    let data = elf.bytes(elf.section(".data").expect(".data")).to_vec();
    Obj { path, text, data }
}

/// Links `obj` with `.text` at `TEXT_BASE` and `.data` at `BUF`; checks the linker changed
/// neither section, so Lean runs what qemu runs. Returns the ELF's path.
fn link(lld: &str, obj: &Obj) -> PathBuf {
    let elf_path = obj.path.with_extension("elf");
    let out = Command::new(lld)
        .args(["-static", "-e", "_start"])
        .arg(format!("-Ttext={TEXT_BASE:#x}"))
        .arg(format!("-Tdata={BUF:#x}"))
        .arg(&obj.path)
        .arg("-o")
        .arg(&elf_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ld.lld failed on {}:\n{}",
        obj.path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = std::fs::read(&elf_path).unwrap();
    let elf = Elf::parse(&bytes).unwrap();
    let text = elf.section(".text").expect("linked .text");
    let data = elf.section(".data").expect("linked .data");
    assert_eq!(text.addr, u64::from(TEXT_BASE), "linked .text address");
    assert_eq!(data.addr, u64::from(BUF), "linked .data address");
    assert_eq!(elf.entry, u64::from(TEXT_BASE), "entry point");
    assert_eq!(elf.bytes(text), obj.text, "the linker changed .text");
    assert_eq!(elf.bytes(data), obj.data, "the linker changed .data");
    elf_path
}

/// What the Rust decoder makes of the whole text: where it ends (the first parcel that is
/// not an instruction of the profile) and the instructions before it.
struct Decoded {
    code: Code,
    /// Address of the first parcel that does not decode.
    end: u32,
    /// `(address, mnemonic, length)` of the instructions before `end`.
    insns: Vec<(u32, String, u8)>,
    /// The compressed forms (`CInstr` variant names) among them.
    cforms: BTreeSet<String>,
}

fn decoded(obj: &Obj) -> Decoded {
    let code = obj.code();
    let walk = code.instructions();
    let (last, body) = walk.split_last().expect("empty text");
    assert!(
        last.1.is_none(),
        "the code ends without a parcel outside the profile"
    );
    let mut insns = Vec::new();
    let mut cforms = BTreeSet::new();
    for (pc, d) in body {
        let d = d.expect("only the last entry has no instruction");
        let mnemonic = d.instr.asm(*pc).split(' ').next().unwrap().to_string();
        if d.len == 2 {
            let h = code.halves[((pc - code.base) / 2) as usize];
            let c = decode_c(h).expect("a decoded 16-bit instruction decodes as compressed");
            cforms.insert(format!("{c:?}").split('(').next().unwrap().to_string());
        }
        insns.push((*pc, mnemonic, d.len));
    }
    Decoded {
        end: last.0,
        code,
        insns,
        cforms,
    }
}

impl Decoded {
    /// The end of the decodable code is an ECALL (0x00000073).
    fn ends_in_ecall(&self) -> bool {
        let i = ((self.end - self.code.base) / 2) as usize;
        self.code.halves.get(i) == Some(&0x0073) && self.code.halves.get(i + 1) == Some(&0)
    }
    fn pc_of(&self, mnemonic: &str) -> u32 {
        self.insns
            .iter()
            .find(|(_, m, _)| m == mnemonic)
            .unwrap_or_else(|| panic!("no {mnemonic} in the program"))
            .0
    }
}

// --- The Lean side -----------------------------------------------------------

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

struct Job {
    name: String,
    text: Vec<u8>,
    data: Vec<u8>,
    out_len: usize,
}

struct Sim {
    pc: u32,
    stuck: bool,
    regs: Vec<u32>,
    mem: Vec<u8>,
}

impl Sim {
    /// A register by ABI name.
    fn reg(&self, name: &str) -> u32 {
        self.regs[REGS.iter().position(|r| *r == name).unwrap()]
    }
}

/// Runs the jobs in one `lake env lean --run scripts/rv32/Sim.lean`, from `TEXT_BASE`, with
/// memory dumped from `BUF`.
fn run_lean(lake: &str, jobs: &[Job]) -> Vec<Sim> {
    let mut input = String::new();
    for j in jobs {
        input.push_str(&format!(
            "{} {TEXT_BASE:x} {FUEL:x} {TEXT_BASE:x} {} {BUF:x} {} {BUF:x} {:x}\n",
            j.name,
            hex(&j.text),
            hex(&j.data),
            j.out_len
        ));
    }
    let mut child = Command::new(lake)
        .args(["env", "lean", "--run"])
        .arg(root().join("scripts/rv32/Sim.lean"))
        // lean-toolchain lives in lean/; elan has no default toolchain in CI.
        .current_dir(root().join("lean"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run `{lake}` (set LAKE): {e}"));
    let mut stdin = child.stdin.take().unwrap();
    // Another thread writes, so a full stdout pipe cannot stall it.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let tail = &stderr[stderr.len().saturating_sub(2000)..];
    assert!(
        out.status.success(),
        "lean exited with {} (build NoCompiler.RV32.Run with lake first): {tail}",
        out.status
    );
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines.len(),
        jobs.len(),
        "lean answered {} of {} programs:\n{}\n{tail}",
        lines.len(),
        jobs.len(),
        &stdout[..stdout.len().min(2000)]
    );
    jobs.iter()
        .zip(lines)
        .map(|(j, l)| {
            let f: Vec<&str> = l.split(' ').collect();
            assert!(
                f.len() == 5 && f[0] == j.name,
                "lean's answer for {}: {}",
                j.name,
                &l[..l.len().min(200)]
            );
            let field = |i: usize, key: &str| f[i].strip_prefix(key).unwrap().to_string();
            let regs = unhex(&field(3, "regs="));
            Sim {
                pc: u32::from_str_radix(&field(1, "pc="), 16).unwrap(),
                stuck: field(2, "stuck=") == "1",
                regs: regs
                    .chunks_exact(4)
                    .map(|c| u32::from_str_radix(&hex(c), 16).unwrap())
                    .collect(),
                mem: unhex(&field(4, "mem=")),
            }
        })
        .collect()
}

/// The generated programs, assembled.
fn generated(clang: &str, tag: &str) -> Vec<Obj> {
    let dir = scratch(tag);
    (0..programs())
        .map(|p| assemble(clang, &dir, &format!("p{p}"), &program(p)))
        .collect()
}

// --- Tests that need no linker or emulator -----------------------------------

const BASE_MNEMONICS: &[&str] = &[
    "lui", "auipc", "jal", "jalr", "beq", "bne", "blt", "bge", "bltu", "bgeu", "lb", "lh", "lw",
    "lbu", "lhu", "sb", "sh", "sw", "addi", "slti", "sltiu", "xori", "ori", "andi", "slli", "srli",
    "srai", "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
    "mulhsu", "mulhu", "div", "divu", "rem", "remu",
];
/// `CInstr` in `src/rv32.rs`, every constructor.
const C_FORMS: &[&str] = &[
    "Addi4spn", "Lw", "Sw", "Addi", "Jal", "Li", "Addi16sp", "Lui", "Srli", "Srai", "Andi", "Sub",
    "Xor", "Or", "And", "J", "Beqz", "Bnez", "Slli", "Lwsp", "Jr", "Mv", "Jalr", "Add", "Swsp",
];

#[test]
fn generated_programs_decode_and_reach_the_whole_profile() {
    let Some(clang) = clang_or_skip("generated_programs_decode_and_reach_the_whole_profile") else {
        return;
    };
    let mut mnemonics = BTreeSet::new();
    let mut cforms = BTreeSet::new();
    let (mut total, mut compressed) = (0, 0);
    for (p, obj) in generated(&clang, "gen").iter().enumerate() {
        let d = decoded(obj);
        assert!(d.ends_in_ecall(), "program {p}: text ends at {:#x}", d.end);
        assert!(
            !obj.data.is_empty() && obj.data.len() == DUMP,
            "program {p}: data"
        );
        let c = d.insns.iter().filter(|(_, _, len)| *len == 2).count();
        assert!(c >= 10, "program {p}: only {c} compressed instructions");
        assert!(
            d.insns.len() > 150,
            "program {p}: {} instructions",
            d.insns.len()
        );
        total += d.insns.len();
        compressed += c;
        mnemonics.extend(d.insns.iter().map(|(_, m, _)| m.clone()));
        cforms.extend(d.cforms);
    }
    eprintln!("{total} instructions, {compressed} compressed");
    // qemu's user mode cannot run them: CSR instructions are outside the comparison
    let csr: Vec<&String> = mnemonics.iter().filter(|m| m.starts_with("csr")).collect();
    assert!(csr.is_empty(), "CSR instructions generated: {csr:?}");
    let missing: Vec<&&str> = BASE_MNEMONICS
        .iter()
        .filter(|m| !mnemonics.contains(**m))
        .collect();
    assert!(missing.is_empty(), "never generated: {missing:?}");
    let missing: Vec<&&str> = C_FORMS.iter().filter(|m| !cforms.contains(**m)).collect();
    assert!(
        missing.is_empty(),
        "compressed forms never generated: {missing:?}"
    );
}

#[test]
fn lean_runs_the_generated_programs_to_the_dump() {
    let test = "lean_runs_the_generated_programs_to_the_dump";
    let Some(clang) = clang_or_skip(test) else {
        return;
    };
    let Some(lake) = lake_or_skip(test) else {
        return;
    };
    let objs = generated(&clang, "lean");
    let jobs: Vec<Job> = objs
        .iter()
        .enumerate()
        .map(|(p, o)| Job {
            name: format!("p{p}"),
            text: o.text.clone(),
            data: o.data.clone(),
            out_len: DUMP,
        })
        .collect();
    let sims = run_lean(&lake, &jobs);
    let mut changed = 0;
    for (p, (obj, sim)) in objs.iter().zip(&sims).enumerate() {
        let d = decoded(obj);
        // Ran through the body to the ECALL, and stopped there for lack of a step.
        assert!(sim.stuck, "program {p}: ran out of fuel at {:#x}", sim.pc);
        assert_eq!(sim.pc, d.end, "program {p}: stopped at {:#x}", sim.pc);
        // The save area: x0 reads 0, and the registers the body never writes are as set.
        let saved = |i: usize| {
            u32::from_le_bytes(
                sim.mem[SCRATCH + 4 * i..SCRATCH + 4 * i + 4]
                    .try_into()
                    .unwrap(),
            )
        };
        assert_eq!(saved(0), 0, "program {p}: x0");
        assert_eq!(saved(2), BUF, "program {p}: sp");
        assert_eq!(saved(27), BUF, "program {p}: s11");
        assert!(
            (1..32).any(|i| saved(i) != 0),
            "program {p}: the save area is empty"
        );
        changed += usize::from(sim.mem[..SCRATCH] != obj.data[..SCRATCH]);
    }
    assert!(
        changed > sims.len() / 2,
        "few programs stored to the buffer: {changed}"
    );
    eprintln!("{} programs run to the dump by Lean", sims.len());
}

/// Results worked out by hand from the ISA manual, not from any implementation.
#[test]
fn lean_gives_hand_computed_results() {
    let test = "lean_gives_hand_computed_results";
    let Some(clang) = clang_or_skip(test) else {
        return;
    };
    let Some(lake) = lake_or_skip(test) else {
        return;
    };
    let asm = "\
.text
.globl _start
_start:
  lui s11, 0x40
  li a0, -2147483648
  li a1, -1
  li a2, 0
  div t0, a0, a1
  rem t1, a0, a1
  div t2, a0, a2
  rem t3, a0, a2
  divu t4, a0, a2
  remu t5, a0, a2
  mulh a3, a0, a1
  mulhu a4, a0, a1
  mulhsu a5, a0, a1
  mulhsu a6, a1, a0
  auipc s0, 0
  c.jal .Lback
.Lback:
  sub s1, ra, s0
  li s2, 0x12345678
  sw s2, 0(s11)
  lbu s3, 1(s11)
  lb s4, 3(s11)
  li s5, 0x87
  sb s5, 8(s11)
  lb s6, 8(s11)
  lh s7, 0(s11)
  li s8, -8
  srai s8, s8, 1
  addi zero, zero, 5
  mv s9, zero
  li s10, 0x80000001
  c.srli s0, 31
  ecall
.data
.balign 4
.zero 16
";
    let dir = scratch("hand");
    let obj = assemble(&clang, &dir, "hand", asm);
    let d = decoded(&obj);
    assert!(d.ends_in_ecall());
    let sims = run_lean(
        &lake,
        &[Job {
            name: "hand".into(),
            text: obj.text.clone(),
            data: obj.data.clone(),
            out_len: 16,
        }],
    );
    let s = &sims[0];
    assert!(s.stuck && s.pc == d.end);
    let want: &[(&str, u32)] = &[
        // INT_MIN / -1 = INT_MIN, INT_MIN % -1 = 0 (overflow), x / 0 = -1 and x % 0 = x.
        ("t0", 0x8000_0000),
        ("t1", 0),
        ("t2", 0xffff_ffff),
        ("t3", 0x8000_0000),
        ("t4", 0xffff_ffff),
        ("t5", 0x8000_0000),
        // (-2^31 * -1) >> 32 = 0; 2^31 * (2^32 - 1) >> 32 = 2^31 - 1;
        // -2^31 * (2^32 - 1) >> 32 = -2^31 (floor); -1 * 2^31 >> 32 = -1.
        ("a3", 0),
        ("a4", 0x7fff_ffff),
        ("a5", 0x8000_0000),
        ("a6", 0xffff_ffff),
        // c.jal at auipc + 4 links auipc + 6.
        ("s1", 6),
        ("s2", 0x1234_5678),
        ("s3", 0x56),
        ("s4", 0x12),
        ("s6", 0xffff_ff87),
        ("s7", 0x5678),
        ("s8", 0xffff_fffc),
        ("s9", 0),
        ("s10", 0x8000_0001),
        // s0 = the auipc's address (0x10000 + ...), shifted right by 31: 0.
        ("s0", 0),
        ("zero", 0),
    ];
    for (r, v) in want {
        assert_eq!(s.reg(r), *v, "{r}: {:x?}", s.regs);
    }
    assert_eq!(&s.mem[..4], &[0x78, 0x56, 0x34, 0x12]);
    assert_eq!(s.mem[8], 0x87);
    assert!(s.mem[4..8].iter().chain(&s.mem[9..]).all(|b| *b == 0));
}

/// Where the profile ends, Lean has no step and the run stops with the state as it was.
#[test]
fn lean_stops_at_what_the_profile_excludes() {
    let test = "lean_stops_at_what_the_profile_excludes";
    let Some(clang) = clang_or_skip(test) else {
        return;
    };
    let Some(lake) = lake_or_skip(test) else {
        return;
    };
    let dir = scratch("neg");
    let cases = negative_cases();
    let objs: Vec<Obj> = cases
        .iter()
        .map(|c| assemble(&clang, &dir, c.name, &c.asm))
        .collect();
    let jobs: Vec<Job> = cases
        .iter()
        .zip(&objs)
        .map(|(c, o)| Job {
            name: c.name.into(),
            text: o.text.clone(),
            data: o.data.clone(),
            out_len: 16,
        })
        .collect();
    let sims = run_lean(&lake, &jobs);
    for ((c, o), s) in cases.iter().zip(&objs).zip(&sims) {
        let d = decoded(o);
        let want = match c.stops_at {
            Stop::End => d.end,
            Stop::Insn(m) => d.pc_of(m),
        };
        assert!(s.stuck, "{}: ran out of fuel", c.name);
        assert_eq!(
            s.pc, want,
            "{}: stopped at {:#x}, want {want:#x}",
            c.name, s.pc
        );
        assert_eq!(s.reg("a0"), 7, "{}: a0", c.name);
        assert_eq!(s.reg("a1"), 0, "{}: a1", c.name);
        assert!(s.mem.iter().all(|b| *b == 0), "{}: memory changed", c.name);
    }
}

enum Stop {
    /// The first parcel the decoder rejects: the ECALL, or the all-zero parcel.
    End,
    /// The instruction with this mnemonic.
    Insn(&'static str),
}

struct Negative {
    name: &'static str,
    asm: String,
    stops_at: Stop,
    /// qemu's end: exit status, or the signal that killed it. `None`: not asserted (qemu
    /// is more permissive than the profile; what it does is printed).
    qemu: Option<Result<i32, i32>>,
}

/// Programs that set a0 = 7, then reach something Lean has no step for. After it come
/// instructions that would change a0 if the run went on.
fn negative_cases() -> Vec<Negative> {
    let head = "\
.text
.globl _start
_start:
  lui s11, 0x40
  li a0, 7
";
    let tail = "\
.data
.balign 4
.zero 16
";
    let exit = "  li a0, 9\n  li a7, 93\n  ecall\n";
    let mk = |name, body: &str, stops_at, qemu| Negative {
        name,
        asm: format!("{head}{body}{tail}"),
        stops_at,
        qemu,
    };
    vec![
        // qemu performs exit(7).
        mk(
            "ecall",
            &format!("  li a7, 93\n  ecall\n{exit}"),
            Stop::End,
            Some(Ok(7)),
        ),
        // qemu: SIGILL.
        mk(
            "zero_parcel",
            &format!("  .hword 0\n{exit}"),
            Stop::End,
            Some(Err(4)),
        ),
        // The ESP32-C61 may do these in pieces and qemu does them; the profile has no step.
        mk(
            "misaligned_lw",
            &format!("  lw a1, 1(s11)\n{exit}"),
            Stop::Insn("lw"),
            None,
        ),
        mk(
            "misaligned_sw",
            &format!("  sw a0, 2(s11)\n{exit}"),
            Stop::Insn("sw"),
            None,
        ),
        mk(
            "misaligned_lh",
            &format!("  lh a1, 3(s11)\n{exit}"),
            Stop::Insn("lh"),
            None,
        ),
    ]
}

// --- Tests against qemu-riscv32 ------------------------------------------------

#[test]
fn qemu_agrees_with_lean_on_random_programs() {
    let test = "qemu_agrees_with_lean_on_random_programs";
    let Some((clang, lld, qemu, lake)) = emulator_tools_or_skip(test) else {
        return;
    };
    let objs = generated(&clang, "qemu");
    let mut want = Vec::new();
    for (p, obj) in objs.iter().enumerate() {
        let elf = link(&lld, obj);
        let out = Command::new(&qemu).arg(&elf).output().unwrap();
        assert!(
            out.status.success(),
            "qemu failed on {}: {:?}\n{}",
            elf.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            out.stdout.len(),
            DUMP,
            "program {p} wrote {} bytes",
            out.stdout.len()
        );
        want.push(out.stdout);
    }
    let jobs: Vec<Job> = objs
        .iter()
        .enumerate()
        .map(|(p, o)| Job {
            name: format!("p{p}"),
            text: o.text.clone(),
            data: o.data.clone(),
            out_len: DUMP,
        })
        .collect();
    let sims = run_lean(&lake, &jobs);
    let mut bad = Vec::new();
    for (p, (sim, qemu_out)) in sims.iter().zip(&want).enumerate() {
        let d = decoded(&objs[p]);
        assert!(
            sim.stuck && sim.pc == d.end,
            "program {p}: lean stopped at {:#x}",
            sim.pc
        );
        if sim.mem != *qemu_out {
            // First difference, as a register name or a buffer offset.
            let i = sim
                .mem
                .iter()
                .zip(qemu_out)
                .position(|(a, b)| a != b)
                .unwrap();
            let at = if i < SCRATCH {
                format!("buffer byte {i}")
            } else {
                format!("register {}", REGS[(i - SCRATCH) / 4])
            };
            bad.push(format!(
                "program {p}: {at} differs (lean {:#04x}, qemu {:#04x}); {}",
                sim.mem[i],
                qemu_out[i],
                objs[p].path.display()
            ));
        }
    }
    eprintln!("{} programs compared with qemu-riscv32", sims.len());
    assert!(
        bad.is_empty(),
        "{} of {} programs differ:\n{}",
        bad.len(),
        sims.len(),
        bad.join("\n")
    );
}

#[test]
fn qemu_traps_or_exits_where_lean_has_no_step() {
    use std::os::unix::process::ExitStatusExt;
    let test = "qemu_traps_or_exits_where_lean_has_no_step";
    let Some((clang, lld, qemu, _lake)) = emulator_tools_or_skip(test) else {
        return;
    };
    let dir = scratch("qemu-neg");
    for c in negative_cases() {
        let obj = assemble(&clang, &dir, c.name, &c.asm);
        let elf = link(&lld, &obj);
        let out = Command::new(&qemu).arg(&elf).output().unwrap();
        let got = match out.status.signal() {
            Some(s) => Err(s),
            None => Ok(out.status.code().unwrap()),
        };
        match c.qemu {
            Some(want) => assert_eq!(got, want, "{}: qemu ended {:?}", c.name, out.status),
            // Printed, not asserted: qemu runs misaligned accesses, the profile does not.
            None => eprintln!("{}: qemu ended {got:?} (Lean has no step)", c.name),
        }
    }
}
