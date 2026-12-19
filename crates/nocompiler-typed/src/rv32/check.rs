//! The RV32 (ILP32) checker, rule by rule the one of `lean/NoCompiler/RV32/Check.lean`.
//!
//! The data shape is the Lean one (phase4-design.md, "U5 が出力する記録の形"):
//!
//! * [`Ty`]: the type of a point, the registers' value types (a register not listed is any word,
//!   x0 is `0`) and facts. No flags, no capabilities: the borrowed ranges are the signature's and
//!   never change, so they are global facts ([`Fn::glob_facts`]) read by every entailment. (Unit
//!   U18b) A borrowed range may have word fields until forgotten: the global facts say
//!   where each lies, a `lw` at one gets the field's type ([`Fn::field_ty`]), stores can discard fields,
//!   and their bytes miss every constant range ([`Fn::fields_ok`]). (Unit U107) An unsigned byte or
//!   halfword load inside a constant word field gets the corresponding little-endian slice.
//!   A returning call may lend overlapping bytes read-write only by forgetting the fields
//!   when no exit fields are required. Tail calls still require separation.
//! * [`Fn`]: the record. Points are parcel indices, `pc_of k = entry + 2k`; `types` has an entry
//!   for the first parcel of each instruction and for no other; `loops` are intervals of points
//!   with a measure.
//! * [`effect`]: the rule table, one [`Effect`] per instruction of the profile; every instruction
//!   it does not name is rejected.
//!
//! [`Fn::check`] is `Fn.check` of the Lean file, conjunct by conjunct and in the same order:
//! `struct_ok` (`structOk`), `fields_ok` (`fieldsOk`), `points_ok` (`pointsOk`), the entry
//! `edge`, then `instr` at every parcel (`instr`, `ruleAt`, `succs`, `retOk`, `edgeOk`, `sub`, `loadOk`, `ioLoadOk`, `storeOk`, `ioStoreOk`). A rejection names the
//! parcel offset and the rule. The Lean checker proves a record sound; this one decides the
//! same record in Rust, with the quantifier-free Presburger procedure (`presburger::prove`) where
//! Lean runs `STy.ent`. Where the two could differ (completeness of the entailment procedure and
//! of the instantiation heuristic, which are untrusted on both sides) the Lean agreement test
//! (`tests/rv32_lean.rs`) is what says so.

use crate::formula::Formula;
use crate::lin::{Lin, Names, Var};
use crate::presburger::{self, Verdict};
use crate::sig::{CapKind, Sig};
use crate::syntax::{FnKind, Mode};
use nocompiler_rv::rv32::{
    BrOp, CsrOp, CsrSrc, Decoded, IOp, Instr, LdOp, ROp, ShOp, StOp, decode_at,
};
use nocompiler_rv::rv32_elf::Code;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

/// 2^32.
pub const TWO32: i128 = 1 << 32;

/// The registers the return check compares with their entry values: `ra`, then sp, gp, tp, s0,
/// s1, s2 to s11 (`keptRegs`).
pub const KEPT: [u8; 16] = [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];

/// The register sp.
pub const SP: u8 = 2;

/// The register gp.
pub const GP: u8 = 3;

/// The peripheral window `[IO_LO, IO_HI)` (`ioWindow` of `RV32/Step.lean`, unit U14a).
pub const IO_LO: i128 = 0x6000_0000;
pub const IO_HI: i128 = 0x600D_0000;

/// The blocks of the peripheral window, `(name, base, denied)`, in address order: the bases of
/// ESP-IDF v6.1.1 `components/soc/esp32c61/register/soc/reg_base.h` inside the window, by the names
/// of docs/rv32/u14-periph-design.md (its table of `reg_base.h`), with the entries of unit U18c
/// (docs/rv32/u18-loaded-ptr-design.md). A block runs from its base to the next one (CACHE, the
/// last, to [`IO_HI`]), so every word of the window is in exactly one block, and every name is used
/// once. U18c adds PSARM_MEM_MONITOR (TRM v1.0 table 5.3-2; RESERVED after it is the TRM's reserved
/// range to AHB_DMA) and splits the span from CPU_APM to PMU at MODEM_SYSCON (`0x600A9C00`),
/// MODEM_LPCON (`0x600AF000`) and I2C_ANA_MST (`0x600AF800`), the bases of
/// `soc/esp32c61/include/modem/reg_base.h`, and around the clock registers a store may write: each
/// range of a modem block is named by its first register (`modem_syscon_reg.h`,
/// `modem_lpcon_reg.h`). Unit U21a (docs/rv32/u21-periph-rest-design.md) cuts five words a store
/// may write out of MSPI0 (XTS_DESTINATION, XTS_DESTROY, XTS_PSEUDO_ROUND_CONF), INTPRI
/// (CPU_INTR_FROM_CPU_0) and CACHE (L1_CACHE_ACS_FAIL_INT_CLR); each range is named by its first
/// register (`spi_mem_c_reg.h`, `intpri_reg.h`, `cache_reg.h`), and MSPI0 + `0x390` to + `0x3ef`,
/// which has none, by the first one after it, REGISTERRND_ECO_HIGH. `denied`: no store may write
/// the block, the table `ioDeny` of `RV32/Step.lean` (units U14a, U18c and U21a), which
/// [`io_deny`] lists and `rv32_lean.rs` checks against Lean. The other blocks are only names, for
/// the report of the blocks a function touches ([`io_block_at`]).
pub const IO_BLOCKS: [(&str, i128, bool); 76] = [
    ("UART0", 0x6000_0000, false),
    ("UART1", 0x6000_1000, false),
    ("MSPI0", 0x6000_2000, true),
    ("MSPI0_XTS_DESTINATION", 0x6000_2344, false),
    ("MSPI0_XTS_PHYSICAL_ADDRESS", 0x6000_2348, true),
    ("MSPI0_XTS_DESTROY", 0x6000_2354, false),
    ("MSPI0_XTS_STATE", 0x6000_2358, true),
    ("MSPI0_XTS_PSEUDO_ROUND_CONF", 0x6000_238C, false),
    ("MSPI0_REGISTERRND_ECO_HIGH", 0x6000_2390, true),
    ("MSPI1", 0x6000_3000, true),
    ("I2C", 0x6000_4000, false),
    ("UART2", 0x6000_6000, false),
    ("LEDC", 0x6000_7000, false),
    ("TIMG0", 0x6000_8000, false),
    ("TIMG1", 0x6000_9000, false),
    ("SYSTIMER", 0x6000_A000, false),
    ("I2S", 0x6000_C000, false),
    ("SARADC", 0x6000_E000, false),
    ("USB_SERIAL_JTAG", 0x6000_F000, false),
    ("INTMTX", 0x6001_0000, true),
    ("SOC_ETM", 0x6001_3000, false),
    ("HINF", 0x6001_6000, false),
    ("SLC", 0x6001_7000, false),
    ("HOST", 0x6001_8000, false),
    ("PVT", 0x6001_9000, false),
    ("PSARM_MEM_MONITOR", 0x6001_A000, true),
    ("RESERVED", 0x6001_B000, false),
    ("AHB_DMA", 0x6008_0000, true),
    ("SPI2", 0x6008_1000, true),
    ("SHA", 0x6008_9000, false),
    ("ECC_MULT", 0x6008_B000, false),
    ("ECDSA", 0x6008_E000, false),
    ("IO_MUX", 0x6009_0000, false),
    ("GPIO", 0x6009_1000, false),
    ("GPIO_EXT", 0x6009_1E00, false),
    ("MEM_MONITOR", 0x6009_2000, true),
    ("PAU", 0x6009_3000, true),
    ("HP_SYSTEM", 0x6009_5000, false),
    ("PCR", 0x6009_6000, false),
    ("TEE", 0x6009_8000, true),
    ("HP_APM", 0x6009_9000, true),
    ("CPU_APM", 0x6009_A000, true),
    ("MODEM_SYSCON", 0x600A_9C00, true),
    ("MODEM_SYSCON_CLK_CONF", 0x600A_9C04, false),
    ("MODEM_SYSCON_CLK_CONF_FORCE_ON", 0x600A_9C08, true),
    ("MODEM_SYSCON_CLK_CONF1", 0x600A_9C14, false),
    ("MODEM_SYSCON_WIFI_BB_CFG", 0x600A_9C18, true),
    ("MODEM_LPCON", 0x600A_F000, true),
    ("MODEM_LPCON_LP_TIMER_CONF", 0x600A_F004, false),
    ("MODEM_LPCON_COEX_LP_CLK_CONF", 0x600A_F008, false),
    ("MODEM_LPCON_WIFI_LP_CLK_CONF", 0x600A_F00C, false),
    ("MODEM_LPCON_MODEM_SRC_CLK_CONF", 0x600A_F010, true),
    ("MODEM_LPCON_CLK_CONF", 0x600A_F018, false),
    ("MODEM_LPCON_CLK_CONF_FORCE_ON", 0x600A_F01C, true),
    ("I2C_ANA_MST", 0x600A_F800, true),
    ("PMU", 0x600B_0000, false),
    ("LP_CLKRST", 0x600B_0400, false),
    ("LP_TIMER", 0x600B_0C00, false),
    ("LP_AON", 0x600B_1000, false),
    ("LP_WDT", 0x600B_1C00, true),
    ("LPPERI", 0x600B_2800, false),
    ("LP_ANA", 0x600B_2C00, false),
    ("LP_TEE", 0x600B_3400, true),
    ("LP_APM", 0x600B_3800, true),
    ("LP_IO_MUX", 0x600B_4000, false),
    ("LP_GPIO", 0x600B_4400, false),
    ("EFUSE0", 0x600B_4800, false),
    ("OTP_DEBUG", 0x600B_4C00, false),
    ("TRACE", 0x600C_0000, false),
    ("BUS_MONITOR", 0x600C_2000, true),
    ("INTPRI", 0x600C_5000, true),
    ("INTPRI_CPU_INTR_FROM_CPU_0", 0x600C_5090, false),
    ("INTPRI_CPU_INTR_FROM_CPU_1", 0x600C_5094, true),
    ("CACHE", 0x600C_8000, true),
    ("CACHE_L1_CACHE_ACS_FAIL_INT_CLR", 0x600C_816C, false),
    ("CACHE_L1_CACHE_ACS_FAIL_INT_RAW", 0x600C_8170, true),
];

/// The end of the `i`th block of [`IO_BLOCKS`]: the next base, or [`IO_HI`] for the last.
fn io_block_end(i: usize) -> i128 {
    IO_BLOCKS.get(i + 1).map_or(IO_HI, |b| b.1)
}

/// The blocks no store may write, `(name, base, size)`: `ioDeny` of `RV32/Step.lean`, in its
/// order (the address order of [`IO_BLOCKS`]).
pub fn io_deny() -> impl Iterator<Item = (&'static str, i128, i128)> {
    IO_BLOCKS
        .iter()
        .enumerate()
        .filter(|(_, b)| b.2)
        .map(|(i, &(name, base, _))| (name, base, io_block_end(i) - base))
}

/// The block of the window that holds the byte at `a`, if `a` is in the window.
pub fn io_block_at(a: i128) -> Option<&'static str> {
    (IO_LO..IO_HI).contains(&a).then(|| {
        let i = IO_BLOCKS.partition_point(|b| b.1 <= a) - 1;
        IO_BLOCKS[i].0
    })
}

/// Every block with its extent, `(name, base, end)`.
pub fn io_blocks() -> impl Iterator<Item = (&'static str, i128, i128)> {
    IO_BLOCKS
        .iter()
        .enumerate()
        .map(|(i, &(name, base, _))| (name, base, io_block_end(i)))
}

/// The blocks of the peripheral window a function reads and writes ([`Fn::io_blocks`]), each in
/// the order of [`IO_BLOCKS`]. A report, not part of any verdict: the theorem does not say which
/// blocks a function touches.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IoBlocks {
    pub reads: Vec<&'static str>,
    pub writes: Vec<&'static str>,
}

impl IoBlocks {
    pub fn is_empty(&self) -> bool {
        self.reads.is_empty() && self.writes.is_empty()
    }
}

/// The global variables a function reads and writes ([`Fn::globals`]), each in the order of the
/// signature's borrows: the symbol a `global` line named, or `[0x.., 0x..)` for a borrow written with
/// numbers. A report, not part of any verdict: the theorem says which ranges a function may touch,
/// not which it does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Globals {
    pub reads: Vec<String>,
    pub writes: Vec<String>,
}

impl Globals {
    pub fn is_empty(&self) -> bool {
        self.reads.is_empty() && self.writes.is_empty()
    }
}

pub type Subst = BTreeMap<Var, Lin>;

/// The rule a rejection is under. `as_str` is what a diagnostic prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// The annotation (`.ann` file) cannot be turned into a record.
    Annotation,
    /// The signature leaves the profile (`sigOk`).
    Sig,
    /// The record's structure (`structOk`).
    Struct,
    /// The recorded points are not exactly the instruction starts (`pointsOk`).
    Points,
    /// An instruction outside the profile (`Instr.effect` is `reject`).
    Profile,
    /// A branch or jump to something that is not a parcel of the function (`target`).
    Target,
    /// An edge: the target's type does not follow, or a variable may not be rebound (`edgeOk`).
    Edge,
    /// A backward edge that does not lower its loop's measure (`edgeOk`).
    Rank,
    /// sp written with anything but the entry sp plus an offset in `[-stack, 0]` (`succs`).
    Sp,
    /// gp written at all (`Effect.writesGp`, refused by `succs`).
    Gp,
    /// A call that the call rule refuses (`callAfter`): a target outside the closed set, a callee
    /// whose entry conditions do not follow, a stack that does not fit.
    Call,
    /// A load outside the borrowed ranges, the stack frame and the peripheral window, or not
    /// aligned (`loadOk`, `stackOk`, `ioLoadOk`).
    Load,
    /// A store outside the borrowed read-write ranges and the stack frame, or not aligned
    /// (`storeOk`, `stackOk`).
    Store,
    /// The return: kept registers, `out` registers and the exit constraint (`retOk`).
    Ret,
}

impl Rule {
    pub fn as_str(self) -> &'static str {
        match self {
            Rule::Annotation => "annotation",
            Rule::Sig => "sig",
            Rule::Struct => "struct",
            Rule::Points => "points",
            Rule::Profile => "profile",
            Rule::Target => "target",
            Rule::Edge => "edge",
            Rule::Rank => "rank",
            Rule::Sp => "sp",
            Rule::Gp => "gp",
            Rule::Call => "call",
            Rule::Load => "load",
            Rule::Store => "store",
            Rule::Ret => "ret",
        }
    }
}

/// A rejection: the rule, the byte offset from the function's start (when it is about one
/// instruction) and what is wrong.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reject {
    pub rule: Rule,
    pub offset: Option<u32>,
    pub line: Option<usize>,
    pub msg: String,
    /// Candidate recovered from the register type for batch checking.
    pub(super) indirect_target: Option<u32>,
}

impl Reject {
    pub fn at(rule: Rule, k: usize, msg: impl Into<String>) -> Reject {
        Reject {
            rule,
            offset: Some((2 * k) as u32),
            line: None,
            msg: msg.into(),
            indirect_target: None,
        }
    }
    pub fn plain(rule: Rule, msg: impl Into<String>) -> Reject {
        Reject {
            rule,
            offset: None,
            line: None,
            msg: msg.into(),
            indirect_target: None,
        }
    }
}

/// The first conjunct of `Fn.check` that is false: what the Lean agreement test says the Lean
/// checker must refuse at (`structOk`, `fieldsOk`, `pointsOk`, the entry edge, or `instr` at a
/// parcel). `NoReturn` is not a conjunct: the Lean checker accepts the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum First {
    StructOk,
    /// (unit U18b) `fieldsOk`: a word field may meet a constant range.
    FieldsOk,
    PointsOk,
    EntryEdge,
    Instr(usize),
    /// (Unit U20b, design question 7 (a)) Every live path ends at a stop, and the signature does not
    /// say `ensures false`. Rust alone refuses this: `Fn.check` accepts it, and the theorem would
    /// say nothing of a return.
    NoReturn,
    /// (Unit U23b, design question 5 (v1)) A `partial` function with a live point from which no
    /// return, tail call or stop is reachable, and the signature does not say `ensures false`. Rust
    /// alone refuses this: `Fn.check` accepts it, and `MeetsP` would say nothing of a return.
    NoExit,
}

/// The result of [`Fn::check`].
#[derive(Clone, Debug, Default)]
pub struct Outcome {
    pub first: Option<First>,
    pub rejects: Vec<Reject>,
}

impl Outcome {
    pub fn accepted(&self) -> bool {
        self.first.is_none()
    }
}

/// The type of a program point.
#[derive(Clone, Debug, PartialEq)]
pub struct Ty {
    /// A conflicting store invalidated the entry field values on this path.
    pub fields_dropped: bool,
    pub saved_word: Option<(Lin, Lin)>,
    pub regs: Vec<(u8, Lin)>,
    pub facts: Vec<Formula>,
    /// The stack slots: the 4-byte word at `sp0 + c` (the entry sp plus `c`) is `int(e)`.
    pub slots: Vec<(i128, Lin)>,
}

fn word_facts(x: Var) -> Vec<Formula> {
    vec![
        Formula::Ge(Lin::var(x)),
        Formula::lt(&Lin::var(x), &Lin::konst(TWO32)).expect("small"),
    ]
}

impl Ty {
    /// The type the record gives a dead point (unit U11): the fact `false`, nothing else.
    pub fn bottom() -> Ty {
        Ty {
            regs: vec![],
            facts: vec![Formula::False],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        }
    }

    /// The type has the fact `false` (it is `bottom`, or a type made from it).
    pub fn is_bottom(&self) -> bool {
        self.facts.contains(&Formula::False)
    }

    /// `Ty.reg`: x0 is `0`, a register not listed has no type.
    pub fn reg(&self, r: u8) -> Option<Lin> {
        if r == 0 {
            return Some(Lin::konst(0));
        }
        self.regs
            .iter()
            .find(|(q, _)| *q == r)
            .map(|(_, e)| e.clone())
    }

    /// `rd` is `e` afterwards; a write to x0 changes nothing.
    pub fn set_reg(&self, rd: u8, e: Lin) -> Ty {
        if rd == 0 {
            return self.clone();
        }
        let mut regs = vec![(rd, e)];
        regs.extend(self.regs.iter().filter(|(q, _)| *q != rd).cloned());
        Ty {
            regs,
            facts: self.facts.clone(),
            fields_dropped: self.fields_dropped,
            saved_word: self.saved_word.clone(),
            slots: self.slots.clone(),
        }
    }

    pub fn add_facts(&self, mut ps: Vec<Formula>) -> Ty {
        ps.extend(self.facts.iter().cloned());
        Ty {
            regs: self.regs.clone(),
            facts: ps,
            fields_dropped: self.fields_dropped,
            saved_word: self.saved_word.clone(),
            slots: self.slots.clone(),
        }
    }

    /// `rd` is the unknown word `x`: `0 <= x < 2^32`.
    pub fn set_any(&self, rd: u8, x: Var) -> Ty {
        self.set_reg(rd, Lin::var(x)).add_facts(word_facts(x))
    }

    /// The largest variable of the type's expressions, facts and slots (0 when it has none).
    pub fn max_var(&self) -> u32 {
        let slots = self
            .slots
            .iter()
            .flat_map(|(_, e)| e.vars())
            .map(|v| v.0)
            .max()
            .unwrap_or(0);
        self.vars()
            .into_iter()
            .map(|v| v.0)
            .max()
            .unwrap_or(0)
            .max(slots)
    }

    /// The variables of the registers' types and the facts, in increasing order (the slots are
    /// not read by the instantiation: `Fn.heur` has none).
    pub fn vars(&self) -> Vec<Var> {
        let mut set = std::collections::BTreeSet::new();
        for (_, e) in &self.regs {
            set.extend(e.vars());
        }
        for f in &self.facts {
            f.vars(&mut set);
        }
        set.into_iter().collect()
    }
}

/// (Unit U15c) What a refused `in` register of a callee says when it is a kept one (gp, say): a
/// kept register keeps its entry value, about which only this function's own `in` clause says
/// anything.
fn kept_in_hint(r: u8) -> String {
    if KEPT[1..].contains(&r) {
        format!(
            "; {} keeps its entry value here, and only this function's own `in {}: int(..)` says what it is (for gp, `in gp: int(__global_pointer$)`)",
            reg_name(r),
            reg_name(r)
        )
    } else {
        String::new()
    }
}

/// `a == b (mod 2^32)`.
pub fn eq_mod32(a: &Lin, b: &Lin) -> Option<Formula> {
    Some(Formula::Dvd(TWO32, a.sub(b)?))
}

/// A loop: an interval of points, the variables its head rebinds, and the measure every
/// backward edge to the head lowers.
#[derive(Clone, Debug, PartialEq)]
pub struct Loop {
    pub head: usize,
    pub last: usize,
    pub vars: Vec<Var>,
    pub meas: Lin,
    /// (Unit U23b) The head's `inv` has no `decreases` (a `partial` function only): `meas` is the
    /// placeholder 0, which no edge checks. Rust-side only; the Lean `Loop` has no such field.
    pub spin: bool,
}

fn in_loop(l: &Loop, k: usize) -> bool {
    l.head <= k && k <= l.last
}

/// How the value an instruction writes is typed (`Form`): as a linear form of the operands' types,
/// or as a fresh variable with facts about it ([`form_tyx`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// `rs1 + sext(imm)`.
    Addi(u8, i32),
    /// `rs1 + rs2`.
    Add(u8, u8),
    /// `rs1 << sh`.
    Slli(u8, u32),
    /// The constant word (`lui`).
    Const(u32),
    /// `rs1 - rs2`.
    Sub(u8, u8),
    /// `rs1 << (rs2 mod 32)`.
    Sll(u8, u8),
    /// `rs1 >> (rs2 mod 32)`.
    Srl(u8, u8),
    /// `rs1 * rs2`.
    Mul(u8, u8),
    /// `rs1 ^ sext(imm)`.
    Xori(u8, i32),
    /// `rs1 & sext(imm)`.
    Andi(u8, i32),
    /// `rs1 & rs2`.
    And(u8, u8),
    Or(u8, u8),
    Ori(u8, i32),
    /// `rs1 >> sh`.
    Srli(u8, u32),
    Srai(u8, u32),
    Mulhu(u8, u8),
    Div(u8, u8),
    Rem(u8, u8),
    Divu(u8, u8),
    Sltiu(u8, i32),
    Slti(u8, i32),
    /// `rs1 % rs2`, unsigned.
    Remu(u8, u8),
    Sltu(u8, u8),
    Slt(u8, u8),
    /// No linear form: an unknown word.
    Any,
}

/// What an instruction does, as far as the checker is concerned (`Effect`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Write(u8, Form),
    Branch(BrOp, u8, u8, i32),
    Jump(i32),
    Ret,
    /// `jal ra, off` or `jalr ra, off(rs1)`: a call, checked by [`Fn::call_after`].
    Call,
    /// `auipc rd, imm`: `rd` is the constant `pc + (imm << 12)`; the immediate is the raw 20 bits.
    Auipc(u8, u32),
    Load(LdOp, u8, u8, i32),
    /// `Store(op, rs1, rs2, off)`: the base is `rs1`; the stored value is not recorded.
    Store(StOp, u8, u8, i32),
    Reject,
}

impl Effect {
    /// The instruction writes gp: a register write, a load or an `auipc` into gp
    /// (`Effect.writesGp`). `jal` and `jalr` into gp are [`Effect::Reject`] already.
    pub fn writes_gp(self) -> bool {
        matches!(
            self,
            Effect::Write(GP, _) | Effect::Load(_, GP, _, _) | Effect::Auipc(GP, _)
        )
    }
}

/// The CSRs an instruction may read (`csrRead` of `RV32/Step.lean`, unit U19a): `cycle`,
/// `mhartid`, `mstatus`, `mtvec`, `mintthresh`, `mintstatus`, and (unit U23c) `mcycle`.
pub const CSR_READ: [u32; 7] = [0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1, 0xB00];

/// The CSRs an instruction may write (`csrWrite`, unit U19a): `mintthresh`.
pub const CSR_WRITE: [u32; 1] = [0x347];

/// A CSR instruction the checker accepts (`csrOk`, the CSR clause of `InstrOk`): it reads only a
/// CSR of [`CSR_READ`] (unit U19b) and writes only one of [`CSR_WRITE`] (unit U19c).
pub fn csr_ok(op: CsrOp, rd: nocompiler_rv::rv32::Reg, src: CsrSrc, c: u32) -> bool {
    (!op.reads(rd) || CSR_READ.contains(&c)) && (!op.writes(src) || CSR_WRITE.contains(&c))
}

/// Why the checker has no rule for a CSR instruction, or `None` if it has one.
pub fn csr_refusal(i: &Instr) -> Option<String> {
    let Instr::Csr(op, rd, src, c) = *i else {
        return None;
    };
    let c = c.value;
    if op.reads(rd) && !CSR_READ.contains(&c) {
        return Some(format!(
            "it reads CSR {c:#x}, which is not in csrRead (cycle, mhartid, mstatus, mtvec, mintthresh, mintstatus, mcycle)"
        ));
    }
    if op.writes(src) && !CSR_WRITE.contains(&c) {
        return Some(format!(
            "it writes CSR {c:#x}, which is not in csrWrite (mintthresh; an `rs1` other than x0 or a nonzero immediate writes, whatever the value)"
        ));
    }
    None
}

/// The rule table (`Instr.effect`).
pub fn effect(i: &Instr) -> Effect {
    use Form as F;
    let w = |rd: nocompiler_rv::rv32::Reg, f: Form| Effect::Write(rd.0, f);
    match *i {
        Instr::Lui(rd, imm) => w(rd, F::Const(imm.value << 12)),
        Instr::IOp(IOp::Addi, rd, rs1, imm) => w(rd, F::Addi(rs1.0, imm.signed())),
        Instr::IOp(IOp::Slti, rd, rs1, imm) => w(rd, F::Slti(rs1.0, imm.signed())),
        Instr::IOp(IOp::Sltiu, rd, rs1, imm) => w(rd, F::Sltiu(rs1.0, imm.signed())),
        Instr::IOp(IOp::Xori, rd, rs1, imm) => w(rd, F::Xori(rs1.0, imm.signed())),
        Instr::IOp(IOp::Ori, rd, rs1, imm) => w(rd, F::Ori(rs1.0, imm.signed())),
        Instr::IOp(IOp::Andi, rd, rs1, imm) => w(rd, F::Andi(rs1.0, imm.signed())),
        Instr::Shift(ShOp::Slli, rd, rs1, sh) => w(rd, F::Slli(rs1.0, sh.value & 31)),
        Instr::Shift(ShOp::Srli, rd, rs1, sh) => w(rd, F::Srli(rs1.0, sh.value & 31)),
        Instr::Shift(ShOp::Srai, rd, rs1, sh) => w(rd, F::Srai(rs1.0, sh.value & 31)),
        Instr::ROp(ROp::Add, rd, rs1, rs2) => w(rd, F::Add(rs1.0, rs2.0)),
        Instr::ROp(ROp::Sub, rd, rs1, rs2) => w(rd, F::Sub(rs1.0, rs2.0)),
        Instr::ROp(ROp::Sll, rd, rs1, rs2) => w(rd, F::Sll(rs1.0, rs2.0)),
        Instr::ROp(ROp::Slt, rd, a, b) => w(rd, F::Slt(a.0, b.0)),
        Instr::ROp(ROp::Sltu, rd, a, b) => w(rd, F::Sltu(a.0, b.0)),
        Instr::ROp(ROp::Xor | ROp::Sra, rd, _, _) => w(rd, F::Any),
        Instr::ROp(ROp::Or, rd, rs1, rs2) => w(rd, F::Or(rs1.0, rs2.0)),
        Instr::ROp(ROp::Srl, rd, rs1, rs2) => w(rd, F::Srl(rs1.0, rs2.0)),
        Instr::ROp(ROp::And, rd, rs1, rs2) => w(rd, F::And(rs1.0, rs2.0)),
        Instr::ROp(ROp::Mul, rd, rs1, rs2) => w(rd, F::Mul(rs1.0, rs2.0)),
        Instr::ROp(ROp::Mulh | ROp::Mulhsu, rd, _, _) => w(rd, F::Any),
        Instr::ROp(ROp::Mulhu, rd, a, b) => w(rd, F::Mulhu(a.0, b.0)),
        Instr::ROp(ROp::Divu, rd, a, b) => w(rd, F::Divu(a.0, b.0)),
        Instr::ROp(ROp::Div, rd, a, b) => w(rd, F::Div(a.0, b.0)),
        Instr::ROp(ROp::Rem, rd, a, b) => w(rd, F::Rem(a.0, b.0)),
        Instr::ROp(ROp::Remu, rd, rs1, rs2) => w(rd, F::Remu(rs1.0, rs2.0)),
        Instr::Branch(op, rs1, rs2, off) => Effect::Branch(op, rs1.0, rs2.0, off.signed()),
        Instr::Jal(rd, off) if rd.0 == 0 => Effect::Jump(off.signed()),
        Instr::Jal(rd, _) if rd.0 == 1 => Effect::Call,
        Instr::Jalr(rd, rs1, off) if rd.0 == 0 && rs1.0 == 1 && off.signed() == 0 => Effect::Ret,
        Instr::Jalr(rd, _, _) if rd.0 == 1 => Effect::Call,
        Instr::Auipc(rd, imm) => Effect::Auipc(rd.0, imm.value),
        Instr::Load(op, rd, rs1, off) => Effect::Load(op, rd.0, rs1.0, off.signed()),
        Instr::Store(op, rs1, rs2, off) => Effect::Store(op, rs1.0, rs2.0, off.signed()),
        Instr::Csr(op, rd, src, c) if csr_ok(op, rd, src, c.value) => w(rd, F::Any),
        _ => Effect::Reject,
    }
}

/// The instruction at parcel `k` of the function's code (`Code.fetch (pcOf k)`).
pub fn fetch(code: &Code, k: usize) -> Option<Decoded> {
    let lo = *code.halves.get(k)?;
    decode_at(lo, code.halves.get(k + 1).copied())
}

/// The function body and, for the supported ROM caller, its two disjoint frame segments.
#[derive(Clone, Copy)]
pub(super) struct FunctionCode<'a> {
    pub body: &'a Code,
    pub frame: Option<&'a super::rom::StackFrame>,
}

impl<'a> From<&'a Code> for FunctionCode<'a> {
    fn from(body: &'a Code) -> Self {
        Self { body, frame: None }
    }
}

// A second context at the same RV32 PCs for the linked twelve-byte prefix.
// The logical size bounds type keys, never the number of bytes to fetch.
pub(super) const FILL_LIMIT: usize = 0x8000_003c;
const FILL_BYTES: [u16; 84] = [
    0x433d, 0x872a, 0x7363, 0x02c3, 0x7793, 0x00f7, 0xefbd, 0xe5ad, 0x7693, 0xff06, 0x8a3d, 0x96ba,
    0xc30c, 0xc34c, 0xc70c, 0xc74c, 0x0741, 0x6be3, 0xfed7, 0xe211, 0x8082, 0x06b3, 0x40c3, 0x068a,
    0x0297, 0x0000, 0x9696, 0x8067, 0x00a6, 0x0723, 0x00b7, 0x06a3, 0x00b7, 0x0623, 0x00b7, 0x05a3,
    0x00b7, 0x0523, 0x00b7, 0x04a3, 0x00b7, 0x0423, 0x00b7, 0x03a3, 0x00b7, 0x0323, 0x00b7, 0x02a3,
    0x00b7, 0x0223, 0x00b7, 0x01a3, 0x00b7, 0x0123, 0x00b7, 0x00a3, 0x00b7, 0x0023, 0x00b7, 0x8082,
    0xf593, 0x0ff5, 0x9693, 0x0085, 0x8dd5, 0x9693, 0x0105, 0x8dd5, 0xb761, 0x9693, 0x0027, 0x0297,
    0x0000, 0x9696, 0x8286, 0x80e7, 0xfa86, 0x8096, 0x17c1, 0x8f1d, 0x963e, 0x74e3, 0xf8c3, 0xb7a5,
];

impl<'a> FunctionCode<'a> {
    pub(super) fn linked_fill(self) -> bool {
        self.frame.is_none() && self.body.base == 0x4003_678e && self.body.halves == FILL_BYTES
    }

    pub fn size(self) -> usize {
        let end = self.frame.map_or(self.body, |f| &f.segs[1]);
        self.index(end.base) + end.halves.len()
    }

    fn index(self, addr: u32) -> usize {
        // A fixed helper may precede its caller. Match RV32 pcOf modulo 2^32.
        addr.wrapping_sub(self.body.base) as usize / 2
    }

    fn segments(self) -> impl Iterator<Item = &'a Code> {
        std::iter::once(self.body).chain(self.frame.into_iter().flat_map(|f| &f.segs))
    }

    pub fn fetch(self, k: usize) -> Option<Decoded> {
        let k = if (0x8000_0023..FILL_LIMIT).contains(&k) && self.linked_fill() {
            k - 0x8000_0000
        } else {
            k
        };
        self.segments()
            .find_map(|s| k.checked_sub(self.index(s.base)).and_then(|i| fetch(s, i)))
    }

    pub fn instructions(self, size: usize) -> Result<Vec<(usize, Decoded)>, (usize, String)> {
        if size == FILL_LIMIT {
            if !self.linked_fill() {
                return Err((0, "the linked ROM memset bytes do not match".into()));
            }
            let mut out = self.instructions(self.size())?;
            for k in (35..60).step_by(2) {
                out.push((0x8000_0000 + k, fetch(self.body, k).unwrap()));
            }
            return Ok(out);
        }
        if self.frame.is_some() && size != self.size() {
            return Err((
                0,
                "the ROM frame record must end at the restore helper".into(),
            ));
        }
        let mut out = Vec::new();
        for s in self.segments() {
            let start = self.index(s.base);
            let end = if self.frame.is_some() {
                start + s.halves.len()
            } else {
                size
            };
            let mut k = start;
            while k < end {
                // Fn.starts excludes padding from the type map. Every live
                // edge (including fallthrough and entry) still needs a type.
                if s.halves.get(k - start) == Some(&0) {
                    k += 1;
                    continue;
                }
                let d = fetch(s, k - start).ok_or_else(|| {
                    (
                        k,
                        "the parcels here do not decode to an RV32IMC instruction".into(),
                    )
                })?;
                let next = k + usize::from(d.len) / 2;
                if next > end {
                    return Err((
                        k,
                        "the instruction runs past the end of the function".into(),
                    ));
                }
                out.push((k, d));
                k = next;
            }
        }
        Ok(out)
    }

    /// Fixed ROM edges. Register values are checked in succs_with_frame.
    pub fn frame_target(self, size: usize, k: usize, d: &Decoded) -> Option<usize> {
        if size == FILL_LIMIT && self.linked_fill() {
            return match k {
                75 => Some(0x8000_0023),
                0x8000_003b => Some(77),
                _ => None,
            };
        }
        let save = &self.frame?.segs[0];
        let start = self.index(save.base);
        match d.instr {
            Instr::Jal(rd, off) if k == 0 && rd.0 == 5 && d.len == 4 => {
                (self.body.base.wrapping_add(off.signed() as u32) == save.base).then_some(start)
            }
            Instr::Jalr(rd, rs, off)
                if k == start + save.halves.len() - 1
                    && rd.0 == 0
                    && rs.0 == 5
                    && off.signed() == 0 =>
            {
                Some(2)
            }
            _ => None,
        }
    }

    pub fn in_frame_save(self, k: usize) -> bool {
        self.frame.is_some_and(|f| {
            let save = &f.segs[0];
            let start = self.index(save.base);
            (start..start + save.halves.len()).contains(&k)
        })
    }
}

/// The index of the parcel at `pc_of k + off`, if it is one of the function's (`Fn.target`).
pub fn target_of(entry: u32, size: usize, k: usize, off: i32) -> Option<usize> {
    let pc = entry.wrapping_add((2 * k) as u32);
    let t = pc.wrapping_add(off as u32);
    let j = (t.wrapping_sub(entry) / 2) as usize;
    (entry.wrapping_add((2 * j) as u32) == t && j < size).then_some(j)
}

/// How a comparison with the window from `lo` reads a register of type `e` (`cmpRead`, unit U13): a
/// constant as its representative in `[lo, lo + 2^32)`, with no condition; any other type as itself,
/// on condition that it lies in the window (`inWindow`). `None` on overflow.
fn cmp_read(lo: i128, e: &Lin) -> Option<(Lin, Option<Formula>)> {
    match e.as_const() {
        Some(c) => Some((Lin::konst(lo + c.checked_sub(lo)?.rem_euclid(TWO32)), None)),
        None => {
            let window = Formula::And(vec![
                Formula::le(&Lin::konst(lo), e)?,
                Formula::lt(e, &Lin::konst(lo + TWO32))?,
            ]);
            Some((e.clone(), Some(window)))
        }
    }
}

/// What `a < b` in the window from `lo` tells the two arms (`ltFacts`): `a < b` and `b ≤ a` of what the
/// words read as, each as `¬g ∨ …` on condition `g` that the operands that are not constants lie in
/// the window. The same formulas as the Lean checker's, so both add the same facts.
fn lt_facts(lo: i128, a: &Lin, b: &Lin) -> Option<(Formula, Formula)> {
    let (a, ga) = cmp_read(lo, a)?;
    let (b, gb) = cmp_read(lo, b)?;
    let g = match (ga, gb) {
        (None, h) => h,
        (Some(g), None) => Some(g),
        (Some(g), Some(h)) => Some(Formula::And(vec![g, h])),
    };
    let only_if = |p: Formula| match &g {
        None => p,
        Some(g) => Formula::Or(vec![Formula::Not(Box::new(g.clone())), p]),
    };
    Some((only_if(Formula::lt(&a, &b)?), only_if(Formula::le(&b, &a)?)))
}

/// The signed window `[-2^31, 2^31)`; the unsigned one starts at 0.
const SIGNED_LO: i128 = -(1 << 31);

/// What a branch tells the two successors (`brFacts`).
fn br_facts(s: &Ty, op: BrOp, rs1: u8, rs2: u8) -> (Vec<Formula>, Vec<Formula>) {
    let lt = |lo: i128, a: &Lin, b: &Lin, taken_lt: bool| match lt_facts(lo, a, b) {
        Some((lt, ge)) if taken_lt => (vec![lt], vec![ge]),
        Some((lt, ge)) => (vec![ge], vec![lt]),
        None => (vec![], vec![]),
    };
    match (op, s.reg(rs1), s.reg(rs2)) {
        (BrOp::Bltu, Some(a), Some(b)) => lt(0, &a, &b, true),
        (BrOp::Bgeu, Some(a), Some(b)) => lt(0, &a, &b, false),
        (BrOp::Blt, Some(a), Some(b)) => lt(SIGNED_LO, &a, &b, true),
        (BrOp::Bge, Some(a), Some(b)) => lt(SIGNED_LO, &a, &b, false),
        (BrOp::Beq, Some(a), Some(b)) => match eq_mod32(&a, &b) {
            Some(f) => (vec![f.clone()], vec![Formula::negate(f)]),
            None => (vec![], vec![]),
        },
        (BrOp::Bne, Some(a), Some(b)) => match eq_mod32(&a, &b) {
            Some(f) => (vec![Formula::negate(f.clone())], vec![f]),
            None => (vec![], vec![]),
        },
        _ => (vec![], vec![]),
    }
}

/// The constant a type says a register has: no variable in it (`litOf`).
fn lit_of(e: Option<Lin>) -> Option<i128> {
    e.and_then(|e| e.as_const())
}

/// The unsigned RV32 word represented by a literal type, modulo 2^32.
fn word_lit(s: &Ty, r: u8) -> Option<u32> {
    lit_of(s.reg(r)).map(|c| c as u32)
}

/// The type of the written value, if it is a linear form of types the point has (`Form.ty`): exact,
/// the word is that expression modulo 2^32. The sp rule needs this.
fn form_ty(s: &Ty, f: Form) -> Option<Lin> {
    match f {
        Form::Addi(rs1, imm) => s.reg(rs1)?.add_const(i128::from(imm)),
        Form::Add(rs1, rs2) => s.reg(rs1)?.add(&s.reg(rs2)?),
        Form::Slli(rs1, sh) => {
            let a = s.reg(rs1)?;
            match a.as_const() {
                Some(c) => Some(Lin::konst(i128::from((c as u32) << sh))),
                None => a.scale(1i128 << sh),
            }
        }
        Form::Srli(rs1, sh) => Some(Lin::konst(i128::from(word_lit(s, rs1)? >> sh))),
        Form::Srai(rs1, sh) => Some(Lin::konst(i128::from(
            ((word_lit(s, rs1)? as i32) >> sh) as u32,
        ))),
        Form::Sltiu(rs1, imm) => Some(Lin::konst(i128::from(word_lit(s, rs1)? < imm as u32))),
        Form::Slti(rs1, imm) => Some(Lin::konst(i128::from((word_lit(s, rs1)? as i32) < imm))),
        Form::Sltu(a, b) => Some(Lin::konst(i128::from(word_lit(s, a)? < word_lit(s, b)?))),
        Form::Slt(a, b) => Some(Lin::konst(i128::from(
            (word_lit(s, a)? as i32) < (word_lit(s, b)? as i32),
        ))),
        Form::Div(a, b) | Form::Rem(a, b) => {
            let x = word_lit(s, a)? as i32;
            let y = word_lit(s, b)? as i32;
            let result = match (f, y) {
                (Form::Div(..), 0) => -1,
                (_, 0) => x,
                (Form::Div(..), _) => x.wrapping_div(y),
                _ => x.wrapping_rem(y),
            };
            Some(Lin::konst(i128::from(result as u32)))
        }
        Form::Divu(a, b) => Some(Lin::konst(i128::from(
            word_lit(s, a)?
                .checked_div(word_lit(s, b)?)
                .unwrap_or(u32::MAX),
        ))),
        Form::Remu(a, b) => {
            let v = word_lit(s, a)?;
            Some(Lin::konst(i128::from(
                v.checked_rem(word_lit(s, b)?).unwrap_or(v),
            )))
        }
        Form::Mulhu(a, b) => Some(Lin::konst(i128::from(
            (u64::from(word_lit(s, a)?) * u64::from(word_lit(s, b)?)) >> 32,
        ))),
        Form::Andi(rs1, imm) => {
            // Keep the mask facts for a known zero, which can supply divisibility witnesses.
            let word = word_lit(s, rs1)?;
            let mask = i128::from(imm as u32);
            if word == 0 && (low_k(mask).is_some() || high_k(mask).is_some()) {
                return None;
            }
            Some(Lin::konst(i128::from(word & imm as u32)))
        }
        Form::And(rs1, rs2) => Some(Lin::konst(i128::from(
            word_lit(s, rs1)? & word_lit(s, rs2)?,
        ))),
        Form::Or(rs1, rs2) => Some(Lin::konst(i128::from(
            word_lit(s, rs1)? | word_lit(s, rs2)?,
        ))),
        Form::Ori(rs1, imm) => Some(Lin::konst(i128::from(word_lit(s, rs1)? | imm as u32))),
        Form::Const(w) => Some(Lin::konst(i128::from(w))),
        Form::Sub(rs1, rs2) => s.reg(rs1)?.sub(&s.reg(rs2)?),
        Form::Sll(rs1, rs2) => {
            let a = s.reg(rs1)?;
            let c = lit_of(s.reg(rs2))?;
            a.scale(1i128 << c.rem_euclid(32))
        }
        Form::Mul(rs1, rs2) => match (s.reg(rs1), lit_of(s.reg(rs2))) {
            (Some(a), Some(c)) => a.scale(c),
            _ => match (lit_of(s.reg(rs1)), s.reg(rs2)) {
                (Some(c), Some(b)) => b.scale(c),
                _ => None,
            },
        },
        Form::Xori(rs1, -1) => Lin::konst(-1).sub(&s.reg(rs1)?),
        _ => None,
    }
}

type Typed = Option<(Lin, Vec<Formula>)>;

/// `x` unknown: `0 <= x < 2^32`.
fn any_ty(x: Var) -> Typed {
    Some((Lin::var(x), word_facts(x)))
}

/// `x` with `0 <= x < bound`.
fn below_ty(x: Var, bound: i128) -> Typed {
    let v = Lin::var(x);
    Some((
        v.clone(),
        vec![Formula::Ge(v.clone()), Formula::lt(&v, &Lin::konst(bound))?],
    ))
}

/// `x` is `a mod 2^k`: `0 <= x < 2^k` and `2^k | a - x` (`lowTy`).
fn low_ty(a: Option<Lin>, x: Var, k: u32) -> Typed {
    let v = Lin::var(x);
    let pk = 1i128 << k;
    let mut fs = vec![Formula::Ge(v.clone()), Formula::lt(&v, &Lin::konst(pk))?];
    if let Some(a) = a {
        fs.push(Formula::Dvd(pk, a.sub(&v)?));
    }
    Some((v, fs))
}

/// The `k <= 32` with `c = 2^k - 1` (`lowK`).
fn low_k(c: i128) -> Option<u32> {
    (0..=32).find(|k| c == (1i128 << k) - 1)
}

/// The `k <= 32` with `c = 2^32 - 2^k` (`highK`).
fn high_k(c: i128) -> Option<u32> {
    (0..=32).find(|k| c == TWO32 - (1i128 << k))
}

/// The type of `u & c`, `u` of type `a`, `0 <= c < 2^32` (`maskTy`).
fn mask_ty(a: Option<Lin>, x: Var, c: i128) -> Typed {
    if let Some(k) = low_k(c) {
        return low_ty(a, x, k);
    }
    let v = Lin::var(x);
    match (high_k(c), a) {
        (Some(k), Some(a)) => {
            let e = a.sub(&v)?;
            Some((
                e.clone(),
                vec![
                    Formula::Ge(v.clone()),
                    Formula::lt(&v, &Lin::konst(1i128 << k))?,
                    Formula::Dvd(1i128 << k, e),
                ],
            ))
        }
        _ => Some((
            v.clone(),
            vec![Formula::Ge(v.clone()), Formula::le(&v, &Lin::konst(c))?],
        )),
    }
}

/// The type of `u % c` unsigned, `u` of type `a`, `0 <= c < 2^32` (`remuTy`).
fn remu_ty(a: Option<Lin>, x: Var, c: i128) -> Typed {
    if c == 0 {
        return any_ty(x);
    }
    if let Some(k) = low_k(c - 1) {
        return low_ty(a, x, k);
    }
    let v = Lin::var(x);
    Some((
        v.clone(),
        vec![Formula::Ge(v.clone()), Formula::le(&v, &Lin::konst(c - 1))?],
    ))
}

/// The four unsigned windows used by RV32 libgcc to index its byte table.
/// The Lean emitter reconstructs the same proposition before kernel checking.
pub(super) fn srl_byte_fact(d: &Lin, k: &Lin) -> Option<Formula> {
    let mut rows = Vec::new();
    for shift in [0, 8, 16, 24] {
        rows.push(Formula::and(vec![
            Formula::eq(k, &Lin::konst(shift))?,
            Formula::Ge(d.clone()),
            Formula::lt(d, &Lin::konst(256 << shift))?,
        ]));
    }
    Some(Formula::or(rows))
}

/// The type of the written value and the facts about the fresh variable `x` that it uses
/// (`Form.tyx`). A linear form has no facts. `None` on arithmetic overflow.
fn form_tyx(s: &Ty, form: Form, x: Var) -> Typed {
    if let Some(e) = form_ty(s, form) {
        return Some((e, vec![]));
    }
    match form {
        Form::Sll(a, _) if lit_of(s.reg(a)) == Some(1) => {
            let mut facts = word_facts(x);
            facts.insert(0, Formula::le(&Lin::konst(1), &Lin::var(x))?);
            Some((Lin::var(x), facts))
        }
        Form::Sll(a, _) if s.reg(a).is_some() => {
            let mut facts = word_facts(x);
            facts.insert(
                0,
                Formula::or(vec![
                    Formula::negate(Formula::Eq(s.reg(a)?.add_const(-1)?)),
                    Formula::le(&Lin::konst(1), &Lin::var(x))?,
                ]),
            );
            Some((Lin::var(x), facts))
        }
        Form::Divu(a, b)
            if s.reg(b)
                .is_some_and(|d| Lin::konst(-1).add(&d).is_some_and(|e| Some(e) == s.reg(a))) =>
        {
            let d = s.reg(b)?;
            let mut facts = word_facts(x);
            let valid = Formula::and(vec![
                Formula::le(&Lin::konst(1), &d)?,
                Formula::lt(&d, &Lin::konst(TWO32))?,
            ]);
            facts.insert(
                0,
                Formula::or(vec![Formula::negate(valid), Formula::Eq(Lin::var(x))]),
            );
            Some((Lin::var(x), facts))
        }
        Form::Srli(_, sh) => below_ty(x, 1i128 << (32 - sh)),
        Form::Srl(rs1, rs2) => match lit_of(s.reg(rs2)) {
            Some(c) => below_ty(x, 1i128 << (32 - c.rem_euclid(32))),
            None if s
                .reg(rs1)
                .zip(s.reg(rs2))
                .and_then(|(d, k)| srl_byte_fact(&d, &k))
                .is_some_and(|f| s.facts.contains(&f)) =>
            {
                below_ty(x, 256)
            }
            None => any_ty(x),
        },
        Form::Andi(rs1, imm) => mask_ty(s.reg(rs1), x, i128::from(imm).rem_euclid(TWO32)),
        Form::And(rs1, rs2) => match (lit_of(s.reg(rs2)), lit_of(s.reg(rs1))) {
            (Some(c), _) => mask_ty(s.reg(rs1), x, c.rem_euclid(TWO32)),
            (None, Some(c)) => mask_ty(s.reg(rs2), x, c.rem_euclid(TWO32)),
            (None, None) => any_ty(x),
        },
        Form::Remu(rs1, rs2) => match lit_of(s.reg(rs2)) {
            Some(c) => remu_ty(s.reg(rs1), x, c.rem_euclid(TWO32)),
            None => any_ty(x),
        },
        Form::Slti(..) | Form::Sltiu(..) | Form::Slt(..) | Form::Sltu(..) => {
            let v = Lin::var(x);
            let mut facts = vec![Formula::Ge(v.clone()), Formula::le(&v, &Lin::konst(1))?];
            if let Form::Sltu(a, b) = form
                && lit_of(s.reg(a)).is_some_and(|n| n.rem_euclid(TWO32) == 255)
                && let Some(d) = s.reg(b)
            {
                let limit = Lin::konst(255);
                let window = Formula::and(vec![
                    Formula::Ge(d.clone()),
                    Formula::lt(&d, &Lin::konst(TWO32))?,
                ]);
                facts.insert(
                    0,
                    Formula::or(vec![
                        Formula::negate(window),
                        Formula::and(vec![Formula::Eq(v.clone()), Formula::le(&d, &limit)?]),
                        Formula::and(vec![
                            Formula::eq(&v, &Lin::konst(1))?,
                            Formula::lt(&limit, &d)?,
                        ]),
                    ]),
                );
            }
            Some((v, facts))
        }
        _ => any_ty(x),
    }
}

fn reg_name(r: u8) -> &'static str {
    crate::isa::Reg(r).name()
}

/// A code region (`Dom`): `(base, bytes)` ranges.
pub type Dom = Vec<(u32, u64)>;

/// A callee in a function's table (`Fn.callees`): its entry, its signature and its full code
/// region (its own parcels and those of its callees).
#[derive(Clone, Debug)]
pub struct Callee {
    pub name: String,
    pub entry: u32,
    pub sig: Sig,
    pub dom: Dom,
    /// (Units U20b, U20c) The callee's stops (its record's `stops`, or for an assumed callee the
    /// ones its screen found): they are among the caller's (`Prog.okAS`), so a call or tail call to
    /// it may end at one of them.
    pub stops: Vec<(u32, String)>,
    /// (Unit U22c) Why the callee may keep the address of a range it is lent after it returns
    /// ([`Fn::keeps_borrow`], or it is assumed): a range of the caller's stack is not lent to it.
    /// A heuristic outside the theorem (LEND-1 in docs/isa/trust.md); `None` when none is seen.
    pub keeps: Option<Retention>,
}

/// LEND-1 diagnostic. Only direct stores have expressions in this callee's namespace.
#[derive(Clone, Debug)]
pub struct Retention {
    pub(super) reason: String,
    pub(super) stored: Option<Vec<Lin>>,
}

/// (Unit U20b) `Dom.mem`: `x` lies in one of the ranges (`(x - base) mod 2^32 < bytes`).
pub fn dom_mem(d: &Dom, x: u32) -> bool {
    d.iter().any(|&(b, n)| u64::from(x.wrapping_sub(b)) < n)
}

/// The ROM is mapped below the IRAM (`0x40800000`) in the ESP32-C61 address space. A call into it
/// needs the ROM image (`--rom`, unit U17a): the firmware ELF has no bytes there.
pub const ROM: std::ops::Range<u32> = 0x4000_0000..0x4080_0000;

/// What `Lean`'s `Fn` has, with the names of the variables for diagnostics.
#[derive(Clone, Debug)]
pub struct Fn {
    pub name: String,
    pub sig: Sig,
    /// The entry address (2-aligned) and the number of 16-bit parcels.
    pub entry: u32,
    /// Entry parcel within a contiguous partial tail component.
    pub start: usize,
    pub size: usize,
    /// The variable standing for the entry value of each kept register, in `KEPT` order.
    pub reg_var: Vec<(u8, Var)>,
    pub loops: Vec<Loop>,
    /// The record: the type before the instruction that starts at each parcel index, in
    /// increasing order of the index.
    pub types: Vec<(usize, Ty)>,
    /// Fresh variables are allocated from here up.
    pub fresh: u32,
    pub names: Names,
    /// Entailment queries asked (for the report).
    pub queries: Cell<u64>,
    /// The functions a call may go to (`callees`): the ones of the closed set that this
    /// function calls, each with its full code region.
    pub callees: Vec<Callee>,
    /// What the image says of addresses outside the set, for the diagnostics of a refused call.
    pub call_names: CallNames,
    /// The tails (unit U16, `tails`): sets of points that no edge leaves. A backward edge into a
    /// tail that does not hold its source needs no loop.
    pub tails: Vec<Vec<usize>>,
    /// (Unit U20b, `stops`) The stops this function calls or jumps to at a live point (entries of
    /// functions that never return to their caller, ABORT-1), by address, with their names, in
    /// increasing order of the address. The theorem is `MeetsStop` with these when there are any.
    pub stops: Vec<(u32, String)>,
}

/// What a refused call's message may say of its target (nothing here changes a verdict).
#[derive(Clone, Debug, Default)]
pub struct CallNames {
    /// The function symbols of the image (and of the ROM image, unit U17a) by address.
    pub symbols: Vec<(u32, String)>,
    /// (unit U17a) Why a call to a ROM address cannot go there, when the set knows more than the
    /// symbols do: a jump-table entry whose implementation is not in the set, a function that
    /// resets the chip, an address that is no ROM function.
    pub rom: BTreeMap<u32, String>,
}

type R<T> = Result<T, Reject>;

/// A borrowed global variable (`globCap`, unit U15b): its byte range `[base, base + len)` and mode.
#[derive(Clone, Copy, Debug)]
struct Glob {
    base: i128,
    len: i128,
    rw: bool,
}

impl Glob {
    fn end(&self) -> i128 {
        self.base + self.len
    }
    /// The range lies inside `x`'s (`coversCap` without the mode).
    fn contains(&self, x: &Glob) -> bool {
        self.base <= x.base && x.end() <= self.end()
    }
    /// `coversCap`: inside, and read-write if `x` is.
    fn covers(&self, x: &Glob) -> bool {
        (self.rw || !x.rw) && self.contains(x)
    }
    fn meets(&self, x: &Glob) -> bool {
        self.base < x.end() && x.base < self.end()
    }
    fn show(&self) -> String {
        format!(
            "bytes [{:#010x}, {:#010x}) {}",
            self.base,
            self.end(),
            if self.rw { "rw" } else { "ro" }
        )
    }
}

/// `globCap`: a borrow of a global variable, an unguarded byte range whose base and length are
/// numbers ([`witness::const_range`](super::witness::const_range)), without fields on entry or exit,
/// not on the heap, at least one byte long and inside the address space. Err says what it is not.
fn glob_cap(b: &crate::sig::SigCap) -> Result<Glob, String> {
    if !super::witness::const_range(b) {
        return Err("its base or length is not a number, or it is guarded".into());
    }
    if b.out_fields.as_ref().is_some_and(|f| !f.is_empty()) {
        return Err("it has exit fields".into());
    }
    let CapKind::Bytes {
        base,
        len,
        mode,
        heap,
        fields,
        u8s,
    } = &b.kind
    else {
        return Err("it is a token".into());
    };
    if *heap || !fields.is_empty() || !u8s.is_empty() {
        return Err("it is on the heap or has fields".into());
    }
    let (base, len) = (base.konst, len.konst);
    if !(0 <= base && 0 < len && base + len <= 1 << 32) {
        return Err(format!(
            "its range ({base:#x}, {len} bytes) is empty or leaves the address space"
        ));
    }
    Ok(Glob {
        base,
        len,
        rw: *mode == Mode::Rw,
    })
}

/// The borrow is a global variable ([`glob_cap`]): what an assumed callee may borrow (unit U22a,
/// design question 5: an assumed callee is lent no range).
pub fn is_global(b: &crate::sig::SigCap) -> bool {
    glob_cap(b).is_ok()
}

/// `globApart`: two global variables of a callee may be lent together: both read-only, or apart.
fn glob_apart(x: &Glob, y: &Glob) -> bool {
    (!x.rw && !y.rw) || x.end() <= y.base || y.end() <= x.base
}

/// A range a callee may be lent ([`lend_cap`]): its base, length, whether it is read-write, and its
/// word fields (unit U22b).
type Lent<'a> = (&'a Lin, &'a Lin, bool, &'a BTreeMap<i128, Lin>);

/// `lendCap` (unit U22a, docs/rv32/u22-callee-cap-design.md (L1)): a borrow a callee may be lent
/// from an argument borrow of its caller, an unguarded byte range that is not a constant range (a
/// global variable is [`glob_cap`]), not on the heap. Word fields may be lent read-only
/// or read-write. A writable loan must have no exit fields.
/// Err says what it is not.
fn lend_cap(b: &crate::sig::SigCap) -> Result<Lent<'_>, String> {
    if b.guard != Formula::True {
        return Err("it is guarded".into());
    }
    if super::witness::const_range(b) {
        return Err("its base and length are numbers".into());
    }
    let CapKind::Bytes {
        base,
        len,
        mode,
        heap,
        fields,
        u8s,
    } = &b.kind
    else {
        return Err("it is a token".into());
    };
    if *heap {
        return Err("it is on the heap".into());
    }
    let out = b.exit_fields();
    if !(out.is_empty() || (u8s.is_empty() && &out == fields)) {
        return Err("its exit fields are not its entry fields".into());
    }
    if !u8s.is_empty() {
        return Err("it has byte (`u8`) fields".into());
    }
    if !out.is_empty() && *mode == Mode::Rw {
        return Err(
            "it is read-write and has fields promised at exit (use an empty exit field map for a writable loan)"
                .into(),
        );
    }
    Ok((base, len, *mode == Mode::Rw, fields))
}

/// `apart a la b lb` (unit U18a): the `la` bytes from `a` and the `lb` bytes from `b` do not meet,
/// as integers. `None` on overflow.
fn apart(a: &Lin, la: &Lin, b: &Lin, lb: &Lin) -> Option<Formula> {
    Some(Formula::or(vec![
        Formula::le(&a.add(la)?, b)?,
        Formula::le(&b.add(lb)?, a)?,
    ]))
}

impl Fn {
    pub fn pc_of(&self, k: usize) -> u32 {
        self.entry
            .wrapping_sub((2 * self.start) as u32)
            .wrapping_add((2 * k) as u32)
    }

    /// (Unit U20b) The addresses of the stops, in the record's order.
    pub fn stop_addrs(&self) -> Vec<u32> {
        self.stops.iter().map(|(a, _)| *a).collect()
    }

    /// As in Lean's `Fn.romFrame`, size spans the gaps for PC arithmetic only.
    pub(super) fn rom_frame(&self) -> Option<&'static [u16]> {
        let [_, restore] = super::rom::frame_helpers(self.entry)?;
        super::rom::frame_body(self.entry).filter(|_| {
            self.size == restore.base.wrapping_sub(self.entry) as usize / 2 + restore.halves.len()
        })
    }

    /// The code region: the function's own parcels (`Fn.dom`).
    pub fn dom(&self) -> Dom {
        if let Some(body) = self.rom_frame() {
            let helpers = super::rom::frame_helpers(self.entry).expect("known ROM frame");
            return std::iter::once((self.entry, 2 * body.len() as u64))
                .chain(helpers.map(|h| h.region()))
                .collect();
        }
        if self.size == FILL_LIMIT && self.entry == 0x4003_678e && self.start == 0 {
            return vec![(self.entry, 168)];
        }
        vec![(self.pc_of(0), 2 * self.size as u64)]
    }

    /// The code region of the function and of every callee (`Fn.fullDom`).
    pub fn full_dom(&self) -> Dom {
        let mut d = self.dom();
        for c in &self.callees {
            d.extend(c.dom.iter().copied());
        }
        d
    }

    pub fn ty_at(&self, k: usize) -> Option<&Ty> {
        self.types.iter().find(|(j, _)| *j == k).map(|(_, t)| t)
    }

    /// Parameters and entry values: never rebound.
    pub fn protected_vars(&self) -> Vec<Var> {
        let mut v = self.sig.params.clone();
        v.extend(self.reg_var.iter().map(|(_, x)| *x));
        v
    }

    /// The facts that hold at every point (`globFacts`): the signature's ([`Fn::sig_facts`]) and
    /// (unit U15c) the `in` clauses of the kept registers ([`Fn::kept_in_facts`]).
    pub fn glob_facts(&self) -> Vec<Formula> {
        let mut v = self.sig_facts();
        v.extend(self.kept_in_facts());
        v
    }

    /// (Unit U15c) What the `in` clause of a kept register says (`in gp: int(c)`), as facts about
    /// the variable of the register's entry value: a word, equal to the clause's expression modulo
    /// 2^32 (`keptInFacts`). The register's type stays that variable ([`Fn::init_ty`]).
    pub fn kept_in_facts(&self) -> Vec<Formula> {
        let mut v = Vec::new();
        for (r, e) in &self.sig.ins {
            if let Some((_, x)) = self.reg_var.iter().find(|(q, _)| *q == r.0) {
                v.extend(eq_mod32(&Lin::var(*x), e));
                v.extend(word_facts(*x));
            }
        }
        v
    }

    /// The facts of the signature alone: the entry constraint, the borrowed capabilities' ranges
    /// and (unit U18b) where each word field lies (`capFactsOf`: `off + 4 ≤ len` and `4 ∣ base +
    /// off`). They mention parameters only (what a witness values, `witness.rs`).
    pub fn sig_facts(&self) -> Vec<Formula> {
        let mut v: Vec<Formula> = self.sig.pre.clone();
        for b in &self.sig.borrow {
            if let CapKind::Bytes {
                base, len, fields, ..
            } = &b.kind
            {
                v.push(Formula::Ge(base.clone()));
                v.push(Formula::Ge(len.clone()));
                if let Some(e) = base
                    .add(len)
                    .and_then(|e| Formula::le(&e, &Lin::konst(TWO32)))
                {
                    v.push(e);
                }
                for off in fields.keys() {
                    v.extend(Formula::le(&Lin::konst(off + 4), len));
                    v.extend(base.add_const(*off).map(|a| Formula::Dvd(4, a)));
                }
            }
        }
        v
    }

    // ---- names, for diagnostics ----

    fn var_name(&self, v: Var) -> String {
        if (v.0 as usize) < self.names.len() {
            self.names.name(v).to_string()
        } else {
            format!("v{}", v.0)
        }
    }

    pub fn show_lin(&self, l: &Lin) -> String {
        let mut parts: Vec<String> = Vec::new();
        for (v, c) in &l.terms {
            let n = self.var_name(*v);
            parts.push(match *c {
                1 => n,
                -1 => format!("-{n}"),
                c => format!("{c}{n}"),
            });
        }
        if l.konst != 0 || parts.is_empty() {
            parts.push(l.konst.to_string());
        }
        parts.join(" + ").replace("+ -", "- ")
    }

    pub fn show_formula(&self, f: &Formula) -> String {
        match f {
            Formula::True => "true".into(),
            Formula::False => "false".into(),
            Formula::Ge(e) => format!("{} >= 0", self.show_lin(e)),
            Formula::Eq(e) => format!("{} = 0", self.show_lin(e)),
            Formula::Dvd(c, e) => format!("{c} | {}", self.show_lin(e)),
            Formula::And(fs) => format!(
                "({})",
                fs.iter()
                    .map(|g| self.show_formula(g))
                    .collect::<Vec<_>>()
                    .join(" && ")
            ),
            Formula::Or(fs) => format!(
                "({})",
                fs.iter()
                    .map(|g| self.show_formula(g))
                    .collect::<Vec<_>>()
                    .join(" || ")
            ),
            Formula::Not(g) => format!("!({})", self.show_formula(g)),
        }
    }

    // ---- entailment ----

    /// `Psi |- goal`, with `Psi` the global facts and the type's (`Fn.ent`). An overflow or a
    /// spent budget is "not entailed".
    pub fn ent(&self, s: &Ty, goal: &Formula) -> bool {
        self.queries.set(self.queries.get() + 1);
        let mut hyps = self.glob_facts();
        hyps.extend(s.facts.iter().cloned());
        presburger::prove(&hyps, goal) == Verdict::Proved
    }

    /// The facts of `s` contradict each other (`Fn.dead`, unit U11): the negation of one of them
    /// follows. The Lean checker asks `¬p` for each fact `p` (its procedure keeps only the facts
    /// that share a variable with the goal, so the goal `false` would see none of them); this asks
    /// the same, after a first query `false` with every fact (which fails on a live type, the usual
    /// case). A spent budget is "not dead": this side may be stricter than Lean, not weaker.
    pub fn dead(&self, s: &Ty) -> bool {
        self.ent(s, &Formula::False)
            && s.facts
                .iter()
                .any(|p| self.ent(s, &Formula::Not(Box::new(p.clone()))))
    }

    /// `a == b (mod 2^32)` under Psi (`Fn.entEq`).
    pub fn ent_eq(&self, s: &Ty, a: &Lin, b: &Lin) -> bool {
        a == b || eq_mod32(a, b).is_some_and(|f| self.ent(s, &f))
    }

    fn subst_lin(l: &Lin, theta: &Subst) -> R<Lin> {
        l.subst_all(theta)
            .ok_or_else(|| Reject::plain(Rule::Edge, "overflow in a substitution"))
    }

    fn subst_formula(f: &Formula, theta: &Subst) -> R<Formula> {
        f.map_lin(&mut |l| l.subst_all(theta))
            .ok_or_else(|| Reject::plain(Rule::Edge, "overflow in a substitution"))
    }

    /// `S <= theta S'`: every fact and register type of `S'` follows from `S` (`Fn.sub`).
    pub fn sub(&self, s: &Ty, theta: &Subst, sp: &Ty) -> R<()> {
        for p in &sp.facts {
            let q = Self::subst_formula(p, theta)?;
            if !self.ent(s, &q) {
                return Err(Reject::plain(
                    Rule::Edge,
                    format!(
                        "the target's fact {} does not follow",
                        self.show_formula(&q)
                    ),
                ));
            }
        }
        for (r, e2) in &sp.regs {
            let want = Self::subst_lin(e2, theta)?;
            match s.reg(*r) {
                None => {
                    return Err(Reject::plain(
                        Rule::Edge,
                        format!(
                            "{} has no type here, the target needs {}",
                            reg_name(*r),
                            self.show_lin(&want)
                        ),
                    ));
                }
                Some(e) => {
                    if !self.ent_eq(s, &e, &want) {
                        return Err(Reject::plain(
                            Rule::Edge,
                            format!(
                                "{} is {} here, the target needs {} (mod 2^32)",
                                reg_name(*r),
                                self.show_lin(&e),
                                self.show_lin(&want)
                            ),
                        ));
                    }
                }
            }
        }
        for (c, e2) in &sp.slots {
            let want = Self::subst_lin(e2, theta)?;
            match s.slots.iter().find(|(d, _)| d == c) {
                None => {
                    return Err(Reject::plain(
                        Rule::Edge,
                        format!(
                            "the stack slot at sp0{c:+} is not known here, the target needs {}",
                            self.show_lin(&want)
                        ),
                    ));
                }
                Some((_, e)) => {
                    if !self.ent_eq(s, e, &want) {
                        return Err(Reject::plain(
                            Rule::Edge,
                            format!(
                                "the stack slot at sp0{c:+} is {} here, the target needs {} (mod 2^32)",
                                self.show_lin(e),
                                self.show_lin(&want)
                            ),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    // ---- instantiation (an untrusted heuristic: `edge_ok` re-checks any theta) ----

    /// Find `theta y` from a register whose target type is `c + a*y + rest` with every variable
    /// of `rest` already known (`STy.solveFrom`).
    fn solve_from(s: &Ty, t: &Ty, theta: &Subst, y: Var, known: &[Var]) -> Option<Lin> {
        t.regs.iter().find_map(|(r, e2)| {
            let e = s.reg(*r)?;
            let a = e2.coef(y);
            if a == 0 {
                return None;
            }
            let mut rest = e2.clone();
            rest.terms.remove(&y);
            if !rest.vars().all(|x| known.contains(&x)) {
                return None;
            }
            let diff = e.sub(&rest.subst_all(theta)?)?;
            if a == 1 || a == -1 {
                diff.scale(a)
            } else if diff.konst % a == 0 && diff.terms.values().all(|c| c % a == 0) {
                Some(Lin {
                    terms: diff.terms.iter().map(|(v, c)| (*v, c / a)).collect(),
                    konst: diff.konst / a,
                })
            } else {
                None
            }
        })
    }

    /// Solve `a = b` for `y` (`STy.solveLin`).
    fn solve_lin(a: &Lin, b: &Lin, y: Var) -> Option<Lin> {
        let k = a.coef(y);
        if k == 0 {
            return None;
        }
        let mut rest = a.clone();
        rest.terms.remove(&y);
        let l = b.sub(&rest)?;
        if l.konst % k == 0 && l.terms.values().all(|c| c % k == 0) {
            Some(Lin {
                terms: l.terms.iter().map(|(v, c)| (*v, c / k)).collect(),
                konst: l.konst / k,
            })
        } else {
            None
        }
    }

    /// Candidates for `y` from a target fact matched against the source facts of the same shape
    /// (`STy.factCands`).
    fn fact_cands(s: &Ty, theta: &Subst, y: Var, p: &Formula) -> Vec<Lin> {
        let mut out = Vec::new();
        match p {
            Formula::Dvd(c, a) => {
                if let Some(a) = a.subst_all(theta) {
                    for q in &s.facts {
                        if let Formula::Dvd(c2, b) = q
                            && c == c2
                            && let Some(e) = Self::solve_lin(&a, b, y)
                        {
                            out.push(e);
                        }
                    }
                }
            }
            Formula::Eq(a) => {
                if let Some(a) = a.subst_all(theta) {
                    for q in &s.facts {
                        if let Formula::Eq(b) = q {
                            out.extend(Self::solve_lin(&a, b, y));
                            out.extend(b.scale(-1).and_then(|nb| Self::solve_lin(&a, &nb, y)));
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// `STy.instantiate`: the substitution for `new_vars` (the variables of the target `t` that
    /// the source `s` does not have), found through the registers and then the facts.
    fn instantiate(s: &Ty, t: &Ty, new_vars: &[Var]) -> Subst {
        let mut known: Vec<Var> = s
            .vars()
            .into_iter()
            .chain(t.vars())
            .filter(|x| !new_vars.contains(x))
            .collect();
        let mut theta = Subst::new();
        for _ in 0..3 {
            for &y in new_vars {
                if theta.contains_key(&y) {
                    continue;
                }
                if let Some(e) = Self::solve_from(s, t, &theta, y, &known) {
                    theta.insert(y, e);
                    known.push(y);
                }
            }
        }
        // `instantiateExt`: more of theta from the target's facts, twice
        for _ in 0..2 {
            for &y in new_vars {
                if theta.contains_key(&y) {
                    continue;
                }
                let mut best: Option<Lin> = None;
                for p in &t.facts {
                    let mut vs = std::collections::BTreeSet::new();
                    p.vars(&mut vs);
                    if !vs.contains(&y) {
                        continue;
                    }
                    for e in Self::fact_cands(s, &theta, y, p) {
                        if !e
                            .vars()
                            .all(|x| !new_vars.contains(&x) || theta.contains_key(&x))
                        {
                            continue;
                        }
                        if best.as_ref().is_none_or(|b| e.terms.len() < b.terms.len()) {
                            best = Some(e);
                        }
                    }
                }
                if let Some(e) = best {
                    theta.insert(y, e);
                }
            }
        }
        theta
    }

    // ---- edges ----

    pub fn loop_at(&self, k: usize) -> Option<&Loop> {
        self.loops.iter().find(|l| l.head == k)
    }

    /// The edge from `k` to `kp` enters a tail: `kp` is in one that `k` is not in (`entersTail`).
    pub fn enters_tail(&self, k: usize, kp: usize) -> bool {
        self.tails
            .iter()
            .any(|t| t.contains(&kp) && !t.contains(&k))
    }

    /// A tail holding `k` that does not hold `kp` (the edge leaves it, `tailsClosed`).
    fn tail_left(&self, k: usize, kp: usize) -> Option<&Vec<usize>> {
        self.tails
            .iter()
            .find(|t| t.contains(&k) && !t.contains(&kp))
    }

    /// Check the edge from instruction `k` (or the entry, `k = None`) to `kp`, the type after
    /// the instruction being `s`, under `theta` (`Fn.edgeOk`).
    fn edge_ok(&self, k: Option<usize>, s: &Ty, sp: &Ty, kp: usize, theta: &Subst) -> R<()> {
        let at = |m: String| match k {
            Some(k) => Reject::at(Rule::Edge, k, m),
            None => Reject::plain(Rule::Edge, m),
        };
        if sp.saved_word.is_some() && sp.saved_word != s.saved_word {
            return Err(at("an edge cannot invent a stored word".into()));
        }
        if s.fields_dropped && !sp.fields_dropped {
            return Err(at("an edge cannot recover forgotten entry fields".into()));
        }
        let back = k.is_some_and(|k| kp <= k);
        if kp >= self.size {
            return Err(at(format!("the edge leaves the function (parcel {kp})")));
        }
        let prot = self.protected_vars();
        for y in theta.keys() {
            if prot.contains(y) {
                return Err(at(format!(
                    "the edge to offset {:#x} would rebind {}, a parameter or an entry value",
                    2 * kp,
                    self.var_name(*y)
                )));
            }
            for l in &self.loops {
                let restricted = match k {
                    Some(k) => in_loop(l, k) && in_loop(l, kp) && !(back && l.head == kp),
                    None => false,
                };
                if restricted && l.meas.vars().any(|x| x == *y) {
                    return Err(at(format!(
                        "an edge inside the loop at offset {:#x} would rebind {}, a variable of its measure",
                        2 * l.head,
                        self.var_name(*y)
                    )));
                }
            }
        }
        // a backward edge into a tail needs no loop (U16)
        let back = back && !k.is_some_and(|k| self.enters_tail(k, kp));
        if back && self.loop_at(kp).is_none() {
            return Err(Reject::at(
                Rule::Rank,
                k.expect("back edge has a source"),
                format!(
                    "backward edge to offset {:#x}, which is not the head of a loop (annotate it with `inv [..] .. decreases ..`) and from which the edge's source can be reached again",
                    2 * kp
                ),
            ));
        }
        self.sub(s, theta, sp)
            .map_err(|e| at(format!("edge to offset {:#x}: {}", 2 * kp, e.msg)))?;
        if let Some(k) = k
            && let Some(t) = self.tail_left(k, kp)
        {
            return Err(Reject::at(
                Rule::Rank,
                k,
                format!(
                    "the edge to offset {:#x} leaves the tail from offset {:#x}",
                    2 * kp,
                    2 * t.iter().min().copied().unwrap_or(k)
                ),
            ));
        }
        if back {
            let k = k.expect("back edge has a source");
            let l = self.loop_at(kp).expect("a loop head, checked above");
            if !in_loop(l, k) {
                return Err(Reject::at(
                    Rule::Rank,
                    k,
                    format!(
                        "backward edge to the loop head at offset {:#x}, from outside the loop's interval",
                        2 * kp
                    ),
                ));
            }
            // (U23b) a `partial` function's loops need no measure (`edgeOk0`)
            if self.sig.partial {
                return Ok(());
            }
            let nonneg = Formula::Ge(l.meas.clone());
            if !self.ent(s, &nonneg) {
                return Err(Reject::at(
                    Rule::Rank,
                    k,
                    format!(
                        "the measure {} of the loop at offset {:#x} is not known to be non-negative",
                        self.show_lin(&l.meas),
                        2 * kp
                    ),
                ));
            }
            let m2 = Self::subst_lin(&l.meas, theta)?;
            let lower = Formula::lt(&m2, &l.meas)
                .ok_or_else(|| Reject::plain(Rule::Rank, "overflow in a measure"))?;
            if !self.ent(s, &lower) {
                return Err(Reject::at(
                    Rule::Rank,
                    k,
                    format!(
                        "the backward edge does not lower the measure {} of the loop at offset {:#x} (it becomes {})",
                        self.show_lin(&l.meas),
                        2 * kp,
                        self.show_lin(&m2)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Check the edge; the instantiation is found heuristically (untrusted, `edge_ok` re-checks).
    /// A target without a recorded type is rejected (`Fn.edge`).
    pub fn edge(&self, k: Option<usize>, s: &Ty, kp: usize) -> R<()> {
        let Some(sp) = self.ty_at(kp) else {
            let m = format!("no type is recorded at offset {:#x}", 2 * kp);
            return Err(match k {
                Some(k) => Reject::at(Rule::Edge, k, m),
                None => Reject::plain(Rule::Edge, m),
            });
        };
        let back = k.is_some_and(|k| kp <= k);
        let sv = s.vars();
        let prot = self.protected_vars();
        // a register whose type is a bare variable that the source does not have there
        let changed: Vec<Var> = sp
            .regs
            .iter()
            .filter_map(|(r, e2)| {
                let y = e2.as_var()?;
                (s.reg(*r).as_ref() != Some(e2)).then_some(y)
            })
            .collect();
        let bindable = |x: Var| {
            !prot.contains(&x)
                && self.loops.iter().all(|l| {
                    let restricted = match k {
                        Some(k) => in_loop(l, k) && in_loop(l, kp) && !(back && l.head == kp),
                        None => false,
                    };
                    !restricted || !l.meas.vars().any(|v| v == x)
                })
        };
        let mut nv: Vec<Var> = Vec::new();
        if back && let Some(l) = self.loop_at(kp) {
            nv.extend(l.vars.iter().copied());
        }
        let mut new_in_target: Vec<Var> =
            sp.vars().into_iter().filter(|x| !sv.contains(x)).collect();
        new_in_target.dedup();
        nv.extend(new_in_target);
        let mut ch: Vec<Var> = changed.into_iter().filter(|x| bindable(*x)).collect();
        ch.sort();
        ch.dedup();
        nv.extend(ch);
        let theta = Self::instantiate(s, sp, &nv);
        match self.edge_ok(k, s, sp, kp, &theta) {
            // a path never taken (U11): `edgeOk0 || (k' < size && dead S)`
            Err(_) if kp < self.size && self.dead(s) => Ok(()),
            r => r,
        }
    }

    // ---- rules ----

    /// A fresh variable for the instruction at a point of type `s` (`freshAt`).
    pub fn fresh_at(&self, s: &Ty) -> Var {
        Var(self.fresh.max(s.max_var() + 1))
    }

    /// A load of `w` bytes at `e` stays inside a borrowed byte capability and is aligned to its
    /// width (`loadOk`). Err names what failed.
    fn load_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), String> {
        let mut why = String::from("there is no borrowed byte range");
        let mut inside = false;
        for b in &self.sig.borrow {
            let CapKind::Bytes { base, len, .. } = &b.kind else {
                continue;
            };
            let lo = Formula::le(base, e);
            let hi = e
                .add_const(i128::from(w))
                .zip(base.add(len))
                .and_then(|(a, b)| Formula::le(&a, &b));
            match (lo, hi) {
                (Some(lo), Some(hi)) => {
                    if !self.ent(s, &lo) {
                        why = format!(
                            "the address {} is not known to be at or above the range's start {}",
                            self.show_lin(e),
                            self.show_lin(base)
                        );
                    } else if !self.ent(s, &hi) {
                        why = format!(
                            "the {w}-byte access at {} is not known to end inside the range [{}, {} + {})",
                            self.show_lin(e),
                            self.show_lin(base),
                            self.show_lin(base),
                            self.show_lin(len)
                        );
                    } else {
                        inside = true;
                        break;
                    }
                }
                _ => why = "overflow".into(),
            }
        }
        if !inside {
            return Err(why);
        }
        if w != 1 && !self.ent(s, &Formula::Dvd(i128::from(w), e.clone())) {
            return Err(format!(
                "the address {} is not known to be a multiple of {w} (a misaligned access gets the machine stuck)",
                self.show_lin(e)
            ));
        }
        Ok(())
    }

    /// A store of `w` bytes at `e` stays inside a borrowed read-write byte capability, misses the 4
    /// bytes of each of that capability's word fields (unit U18b), and is aligned to its width
    /// (`storeOk`). Err names what failed.
    fn store_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), String> {
        self.borrowed_store(s, e, w, false)
    }

    fn borrowed_store(&self, s: &Ty, e: &Lin, w: u32, forget: bool) -> Result<(), String> {
        let mut why = String::from("there is no borrowed read-write byte range");
        let mut inside = false;
        for b in &self.sig.borrow {
            let CapKind::Bytes {
                base,
                len,
                mode,
                fields,
                ..
            } = &b.kind
            else {
                continue;
            };
            if *mode != Mode::Rw {
                continue;
            }
            let lo = Formula::le(base, e);
            let hi = e
                .add_const(i128::from(w))
                .zip(base.add(len))
                .and_then(|(a, b)| Formula::le(&a, &b));
            match (lo, hi) {
                (Some(lo), Some(hi)) => {
                    if !self.ent(s, &lo) {
                        why = format!(
                            "the address {} is not known to be at or above the range's start {}",
                            self.show_lin(e),
                            self.show_lin(base)
                        );
                    } else if !self.ent(s, &hi) {
                        why = format!(
                            "the {w}-byte store at {} is not known to end inside the range [{}, {} + {})",
                            self.show_lin(e),
                            self.show_lin(base),
                            self.show_lin(base),
                            self.show_lin(len)
                        );
                    } else if !forget
                        && let Some(off) = fields.keys().find(|off| {
                            !base
                                .add_const(**off)
                                .and_then(|a| {
                                    apart(e, &Lin::konst(i128::from(w)), &a, &Lin::konst(4))
                                })
                                .is_some_and(|f| self.ent(s, &f))
                        })
                    {
                        why = format!(
                            "the {w}-byte store at {} is not known to miss the word field at {} + {off}; a field holds at every point, so no store may change it",
                            self.show_lin(e),
                            self.show_lin(base)
                        );
                    } else {
                        inside = true;
                        break;
                    }
                }
                _ => why = "overflow".into(),
            }
        }
        if !inside {
            return Err(why);
        }
        if w != 1 && !self.ent(s, &Formula::Dvd(i128::from(w), e.clone())) {
            return Err(format!(
                "the address {} is not known to be a multiple of {w} (a misaligned access gets the machine stuck)",
                self.show_lin(e)
            ));
        }
        Ok(())
    }

    /// A load of `w` bytes at `e` is a word of the peripheral window (`ioLoadOk`, unit U14b): `w`
    /// is 4, the four bytes lie in `[0x60000000, 0x600D0000)` and `e` is 4-aligned. The
    /// conjuncts are Lean's; only the order differs, which changes the message, not the verdict.
    /// Err is `None` when the address is not known to be at or above the window's start (the
    /// access was not meant for the window), and otherwise names what failed.
    fn io_load_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), Option<String>> {
        self.io_word_ok(s, e, w, false)
    }

    /// The conjuncts of `ioLoadOk`, for a load or (`store`) a store; only the width's message
    /// differs.
    fn io_word_ok(&self, s: &Ty, e: &Lin, w: u32, store: bool) -> Result<(), Option<String>> {
        if !Formula::le(&Lin::konst(IO_LO), e).is_some_and(|f| self.ent(s, &f)) {
            return Err(None);
        }
        if w != 4 {
            return Err(Some(if store {
                format!(
                    "a {w}-byte store to the peripheral window (only `sw`, a 4-byte word, may write it)"
                )
            } else {
                format!(
                    "a {w}-byte load from the peripheral window (only `lw`, a 4-byte word, may read it)"
                )
            }));
        }
        if !e
            .add_const(4)
            .and_then(|t| Formula::le(&t, &Lin::konst(IO_HI)))
            .is_some_and(|f| self.ent(s, &f))
        {
            return Err(Some(format!(
                "the 4-byte access at {} is not known to end inside the peripheral window [0x60000000, 0x600d0000)",
                self.show_lin(e)
            )));
        }
        if !self.ent(s, &Formula::Dvd(4, e.clone())) {
            return Err(Some(format!(
                "the address {} in the peripheral window is not known to be a multiple of 4",
                self.show_lin(e)
            )));
        }
        Ok(())
    }

    /// A store of `w` bytes at `e` is a word of the window that a store may write (`ioStoreOk`,
    /// unit U14c): the conjuncts of `ioLoadOk`, then, for each block `[b, b + n)` of `io_deny()` in
    /// order, `e + 4 ≤ b ∨ b + n ≤ e`. Err as for `io_load_ok`; a block not shown apart is named.
    fn io_store_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), Option<String>> {
        self.io_word_ok(s, e, w, true)?;
        for (name, b, n) in io_deny() {
            let apart = e.add_const(4).and_then(|t| {
                Some(Formula::Or(vec![
                    Formula::le(&t, &Lin::konst(b))?,
                    Formula::le(&Lin::konst(b + n), e)?,
                ]))
            });
            if !apart.is_some_and(|f| self.ent(s, &f)) {
                return Err(Some(format!(
                    "the 4-byte store at {} is not known to be apart from {name} [{b:#x}, {:#x}), a block no store may write",
                    self.show_lin(e),
                    b + n
                )));
            }
        }
        Ok(())
    }

    // ---- the stack frame (U8) ----

    /// The variable of the entry sp (`spVar`).
    fn sp_var(&self) -> Option<Var> {
        self.reg_var.iter().find(|(r, _)| *r == SP).map(|(_, x)| *x)
    }

    /// What is known of the entry sp `sp0`, read by the queries of a stack access only
    /// (`spFacts`): in the address space, 16-aligned, at least `stack`.
    fn sp_facts(&self) -> Vec<Formula> {
        match self.sp_var() {
            Some(x) => {
                let mut v = word_facts(x);
                v.push(Formula::Dvd(16, Lin::var(x)));
                if let Some(f) = Formula::le(&Lin::konst(self.sig.stack), &Lin::var(x)) {
                    v.push(f);
                }
                v
            }
            None => vec![],
        }
    }

    fn stack_global_facts(&self) -> Vec<Formula> {
        let Some(sp) = self.sp_var().filter(|_| self.sig.stack > 0) else {
            return Vec::new();
        };
        let mut base = Lin::var(sp);
        base.konst = -self.sig.stack;
        self.sig
            .borrow
            .iter()
            .filter_map(|b| glob_cap(b).ok())
            .filter_map(|g| {
                apart(
                    &base,
                    &Lin::konst(self.sig.stack),
                    &Lin::konst(g.base),
                    &Lin::konst(g.len),
                )
            })
            .collect()
    }

    /// `e` is `sp0 + c`, syntactically (`offOf`): the only variable is sp0's, with coefficient 1.
    fn off_of(&self, e: &Lin) -> Option<i128> {
        let x = self.sp_var()?;
        (e.terms.len() == 1 && e.coef(x) == 1).then_some(e.konst)
    }

    /// A load or store of `w` bytes at `e` is in the stack region `[sp0 - stack, sp0)`, not below
    /// the current sp, and aligned to its width (`stackOk`). Err names what failed.
    fn stack_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), String> {
        let (Some(x), Some(es)) = (self.sp_var(), s.reg(SP)) else {
            return Err("sp has no type".into());
        };
        let s1 = s.add_facts(self.sp_facts());
        let vx = Lin::var(x);
        let low = vx.add_const(-self.sig.stack);
        let top = e.add_const(i128::from(w));
        if !low
            .and_then(|l| Formula::le(&l, &es))
            .is_some_and(|f| self.ent(&s1, &f))
        {
            return Err("sp is not known to be within `stack` of the entry sp".into());
        }
        if !Formula::le(&es, e).is_some_and(|f| self.ent(&s1, &f)) {
            return Err(format!(
                "the address {} is not known to be at or above the current sp {}",
                self.show_lin(e),
                self.show_lin(&es)
            ));
        }
        if !top
            .and_then(|t| Formula::le(&t, &vx))
            .is_some_and(|f| self.ent(&s1, &f))
        {
            return Err(format!(
                "the {w}-byte access at {} is not known to end below the entry sp",
                self.show_lin(e)
            ));
        }
        if w != 1 && !self.ent(&s1, &Formula::Dvd(i128::from(w), e.clone())) {
            return Err(format!(
                "the address {} is not known to be a multiple of {w} (a misaligned access gets the machine stuck)",
                self.show_lin(e)
            ));
        }
        Ok(())
    }

    /// The slots after a store of `w` bytes of `v` at `e` in the stack (`slotsAfter`): the
    /// overlapped ones go; a 4-byte store at a known offset becomes a slot; an unknown offset
    /// forgets them all.
    fn slots_after(&self, s: &Ty, e: &Lin, w: u32, v: Option<Lin>) -> Vec<(i128, Lin)> {
        let Some(c) = self.off_of(e) else {
            return vec![];
        };
        let w = i128::from(w);
        let kept = s
            .slots
            .iter()
            .filter(|(d, _)| d + 4 <= c || c + w <= *d)
            .cloned();
        match v {
            Some(v) if w == 4 => std::iter::once((c, v)).chain(kept).collect(),
            _ => kept.collect(),
        }
    }

    /// The type of the slot a load at `e` reads, if it is one (`slotTy`).
    fn slot_ty(&self, s: &Ty, e: &Lin) -> Option<Lin> {
        let c = self.off_of(e)?;
        s.slots
            .iter()
            .find(|(d, _)| *d == c)
            .map(|(_, v)| v.clone())
    }

    /// The type after a load into `rd`, using the exact loaded value when available (`loadTyOf`).
    fn load_ty_of(&self, s: &Ty, op: LdOp, rd: u8, v: Option<Lin>) -> Ty {
        match (op, v) {
            (LdOp::Lw | LdOp::Lbu | LdOp::Lhu, Some(v)) => s.set_reg(rd, v),
            _ => self.write_ty(s, rd, Form::Any),
        }
    }

    /// The type after a load from the stack into `rd` (`loadTy`).
    fn load_ty(&self, s: &Ty, op: LdOp, rd: u8, e: &Lin) -> Ty {
        let v = if op == LdOp::Lw {
            self.slot_ty(s, e)
        } else {
            None
        };
        self.load_ty_of(s, op, rd, v)
    }

    /// (Unit U18b) The type of the word a 4-byte load at `e` reads from a borrowed range, if `e`
    /// is, modulo 2^32, the address of a word field of a borrowed capability (`fieldTy`): the
    /// field's expression, from the first such field (borrows in order, fields by offset).
    pub fn field_ty(&self, s: &Ty, e: &Lin) -> Option<Lin> {
        if s.fields_dropped {
            return s
                .saved_word
                .as_ref()
                .filter(|(a, _)| a == e)
                .map(|(_, v)| v.clone());
        }
        self.sig.borrow.iter().find_map(|b| match &b.kind {
            CapKind::Bytes { base, fields, .. } => fields.iter().find_map(|(off, ty)| {
                base.add_const(*off)
                    .filter(|a| self.ent_eq(s, e, a))
                    .map(|_| ty.clone())
            }),
            CapKind::Token(_) => None,
        })
    }

    /// Exact result of a borrowed load from an invariant field (`fieldLoadTy`).
    fn field_load_ty(&self, s: &Ty, op: LdOp, e: &Lin) -> Option<Lin> {
        let offsets: &[i128] = match op {
            LdOp::Lw => return self.field_ty(s, e),
            LdOp::Lbu => &[0, 1, 2, 3],
            LdOp::Lhu => &[0, 2],
            _ => return None,
        };
        offsets.iter().find_map(|&offset| {
            let base = e.add_const(-offset)?;
            let word = lit_of(self.field_ty(s, &base))?.rem_euclid(TWO32);
            Some(Lin::konst((word >> (8 * offset)) % (1 << (8 * op.width()))))
        })
    }

    /// What a rejected access says: why it is not in a borrowed range, and, when the signature has a
    /// stack, why it is not in the stack frame either.
    fn access_msg(&self, heap: Result<(), String>, stack: String) -> String {
        let heap = heap.err().unwrap_or_default();
        if self.sig.stack > 0 {
            format!("{heap}; and it is not in the stack frame: {stack}")
        } else {
            heap
        }
    }

    /// The type after writing `rd` by `form` (`writeTy`).
    fn write_ty(&self, s: &Ty, rd: u8, form: Form) -> Ty {
        let x = self.fresh_at(s);
        match form_tyx(s, form, x) {
            Some((e, fs)) => s.set_reg(rd, e).add_facts(fs),
            None => s.set_any(rd, x),
        }
    }

    // ---- calls (U9b) ----

    /// The address a call at point `k` goes to: `jal`'s, or `jalr`'s when the register is a known
    /// constant (`callTarget`). Err says why not.
    pub(crate) fn call_target(&self, k: usize, s: &Ty, i: &Instr) -> Result<u32, String> {
        match *i {
            Instr::Jal(_, off) => Ok(self.pc_of(k).wrapping_add(off.signed() as u32)),
            Instr::Jalr(_, rs1, off) => match s.reg(rs1.0) {
                Some(e) if e.terms.is_empty() => {
                    let c = e.konst.rem_euclid(TWO32) as u32;
                    Ok(c.wrapping_add(off.signed() as u32) & !1)
                }
                Some(e) => Err(format!(
                    "{} has value {}, which is not a known constant",
                    reg_name(rs1.0),
                    self.show_lin(&e)
                )),
                None => Err(format!("{} has no type here", reg_name(rs1.0))),
            },
            _ => Err("not a call".into()),
        }
    }

    /// U54. A conservative subset of Lean's interval bounds. Never drop a
    /// value just because it maps outside the body or to an untyped point.
    pub(super) fn indirect_points(&self, s: &Ty, i: &Instr) -> Option<Vec<usize>> {
        let Instr::Jalr(rd, rs, off) = *i else {
            return None;
        };
        if rd.0 != 0 || (rs.0 == 1 && off.signed() == 0) {
            return None;
        }
        let e = s.reg(rs.0)?;
        let (lo, hi, stride) = match e.terms.len() {
            0 => (0, 0, 0i128),
            1 => {
                let (&x, &a) = e.terms.first_key_value()?;
                let (mut lo, mut hi) = (i128::MIN, i128::MAX);
                let global = self.glob_facts();
                let mut pending = s.facts.iter().chain(&global).collect::<Vec<_>>();
                while let Some(f) = pending.pop() {
                    match f {
                        Formula::And(ps) => pending.extend(ps),
                        Formula::Ge(b) | Formula::Eq(b) if b.terms.len() == 1 => {
                            let eq = matches!(f, Formula::Eq(_));
                            match b.terms.get(&x) {
                                Some(1) => {
                                    let v = b.konst.checked_neg()?;
                                    lo = lo.max(v);
                                    if eq {
                                        hi = hi.min(v);
                                    }
                                }
                                Some(-1) => {
                                    hi = hi.min(b.konst);
                                    if eq {
                                        lo = lo.max(b.konst);
                                    }
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
                if !(0..16).contains(&hi.checked_sub(lo)?) {
                    return None;
                }
                (lo, hi, a)
            }
            _ => return None,
        };
        let mut points = Vec::new();
        for n in lo..=hi {
            let value = (e.konst as u32).wrapping_add((stride as u32).wrapping_mul(n as u32));
            let t = value.wrapping_add(off.signed() as u32) & !1;
            let k = (t.wrapping_sub(self.pc_of(0)) / 2) as usize;
            if k >= self.size || self.pc_of(k) != t {
                return None;
            }
            if !points.contains(&k) {
                points.push(k);
            }
        }
        Some(points)
    }

    pub(crate) fn unsupported_link(&self, k: usize, i: &Instr) -> Option<Reject> {
        let (Instr::Jal(rd, _) | Instr::Jalr(rd, _, _)) = i else {
            return None;
        };
        (rd.0 > 1).then(|| {
            Reject::at(
                Rule::Profile,
                k,
                format!(
                    "`{}` is outside the profile: calls must use ra as the link register",
                    i.asm(self.pc_of(k))
                ),
            )
        })
    }

    // Only on rejection: distinguish a missing member from an edge the scan
    // cannot discover, even if the user includes both functions.
    pub(crate) fn indirect_error(
        &self,
        code: &Code,
        k: usize,
        s: &Ty,
        i: &Instr,
    ) -> Option<Reject> {
        let Instr::Jalr(rd, ..) = i else { return None };
        let tail = self.tail_shaped(k, i);
        if !tail && rd.0 != 1 {
            return None;
        }
        let bad = |msg| Some(Reject::at(Rule::Call, k, msg));
        let t = match self.call_target(k, s, i) {
            Ok(t) => t,
            Err(m) if tail => {
                return bad(format!(
                    "cannot resolve this indirect jump as a tail call: {m}. An internal jump needs a bounded target and checked edges to all destinations"
                ));
            }
            Err(_) => return None,
        };
        if self.callees.iter().any(|c| c.entry == t) {
            return None;
        }
        let internal = dom_mem(&self.dom(), t);
        if tail && internal {
            return bad(format!(
                "indirect jump to {t:#010x} within this function has no valid checked edge"
            ));
        }
        let scanned = super::scan_calls(code, code.halves.len());
        if t == self.entry || scanned.get(&k) == Some(&Some(t)) {
            return None;
        }
        let name = self
            .call_names
            .symbols
            .iter()
            .find(|(a, _)| *a == t)
            .map(|(_, n)| format!(" `{n}`"))
            .unwrap_or_default();
        let mut reject = Reject::at(
            Rule::Call,
            k,
            format!(
                "indirect target{name} ({t:#010x}) is missing from this caller's callee table. The instruction scan cannot discover this edge from the register type alone. For a callee in the closed set, add `#: target {t:#010x}` in `[at .L{}_{:x}]`",
                super::bare_name(&self.name),
                2 * k
            ),
        );
        if !internal && scanned.get(&k) == Some(&None) {
            let queries = self.queries.get();
            reject.indirect_target = (!self.dead(s)).then_some(t);
            self.queries.set(queries);
        }
        Some(reject)
    }

    /// Why a call to `t` is not to a function of the closed set.
    fn outside_msg(&self, t: u32) -> String {
        // a call that is never made needs no callee (U11)
        const DEAD: &str = ". A call on a path that the facts rule out is accepted without it: if the call is never made (an `assert` on an argument), say so in the entry constraint (`where`), with the bounds of the word (`0 < p ∧ p < 2^32`, not `p ≠ 0`); a comparison (`bltu`, `bge`, ...) tells only of operands inside its window (`0 ≤ x ∧ x ≤ 5`, not `x ≤ 5`)";
        let named = self
            .call_names
            .symbols
            .iter()
            .find(|(a, _)| *a == t)
            .map(|(_, n)| n);
        let msg = match named {
            _ if self.call_names.rom.contains_key(&t) => self.call_names.rom[&t].clone(),
            Some(n) if n == &self.name => format!(
                "the call goes to {t:#010x}, this function itself; a recursive call is not supported (the closed set has no cycle)"
            ),
            Some(n) => {
                let mut names: Vec<_> = self
                    .call_names
                    .symbols
                    .iter()
                    .filter(|(addr, _)| *addr == t)
                    .map(|(_, name)| name.as_str())
                    .collect();
                names.sort_unstable();
                names.dedup();
                if names.len() > 1 {
                    format!(
                        "the call goes to {t:#010x}, which is not in the closed set. These symbols share the entry: {}. Use the name matching the contract in `--function NAME --ann FILE.ann` or `--assume NAME=FILE.ann` (the result is then `proved_assuming`)",
                        names.join(", ")
                    )
                } else {
                    format!(
                        "the call goes to `{n}` ({t:#010x}), which is not in the closed set: add `--function {n} --ann FILE.ann` so that it is proved in the same run, or `--assume {n}=FILE.ann` to assume its contract (the result is then `proved_assuming`)"
                    )
                }
            }
            None if ROM.contains(&t) => format!(
                "the call goes to {t:#010x}, in the ROM region ({:#010x}..{:#010x}): give the ROM image (`--rom {}`) and add the ROM function to the set (`--function IMPL --ann FILE.ann`) or assume it (`--assume IMPL=FILE.ann`)",
                ROM.start,
                ROM.end,
                super::rom::FILE
            ),
            None => format!(
                "the call goes to {t:#010x}, which is not the entry of a function symbol of the image, and not in the closed set"
            ),
        };
        if named == Some(&self.name) {
            msg
        } else {
            msg + DEAD
        }
    }

    /// The shape of a callee's signature that a call can use (`calleeSigOk`). Err says what is
    /// outside it. Its only capabilities are borrowed global variables ([`glob_cap`], unit U15b)
    /// and (unit U22a) ranges a caller may lend ([`lend_cap`]). Whether they may be lent together
    /// is decided at the call ([`Fn::lend_ok`]).
    fn callee_sig_ok(g: &Sig) -> Result<(), String> {
        if !(g.take.is_empty() && g.give.is_empty()) {
            return Err("it takes or gives a capability, which a call does not support".into());
        }
        for b in &g.borrow {
            if let (Err(gm), Err(lm)) = (glob_cap(b), lend_cap(b)) {
                let m = if super::witness::const_range(b) {
                    gm
                } else {
                    lm
                };
                return Err(format!(
                    "it borrows a range that is neither a global variable nor a range a caller can lend ({m}); a callee may borrow global variables (`global SYM ro|rw`, or `borrow ADDR ↦ bytes[N] ro|rw` with numbers) and, unit U22a, unguarded ranges that are not on the heap, with word fields only (writable loans require empty exit fields)"
                ));
            }
        }
        let mut scope: std::collections::BTreeSet<Var> = g.params.iter().copied().collect();
        let in_params = |vs: &std::collections::BTreeSet<Var>| vs.iter().all(|v| scope.contains(v));
        for (r, e) in &g.ins {
            if r.0 == 1 {
                return Err("it takes an argument in ra, which the call overwrites".into());
            }
            if !e.vars().all(|v| scope.contains(&v)) {
                return Err("an `in` register mentions a variable that is not a parameter".into());
            }
        }
        let mut pre = std::collections::BTreeSet::new();
        for f in &g.pre {
            f.vars(&mut pre);
        }
        if !in_params(&pre) {
            return Err("its entry constraint mentions a variable that is not a parameter".into());
        }
        scope.extend(g.out_vars.iter().copied());
        let mut post = std::collections::BTreeSet::new();
        for f in &g.post {
            f.vars(&mut post);
        }
        if !g
            .outs
            .iter()
            .all(|(_, e)| e.vars().all(|v| scope.contains(&v)))
            || !post.iter().all(|v| scope.contains(v))
        {
            return Err(
                "its exit mentions a variable that is neither a parameter nor an `out` variable"
                    .into(),
            );
        }
        let nodup =
            |v: &[Var]| v.iter().collect::<std::collections::BTreeSet<_>>().len() == v.len();
        if !nodup(&g.out_vars)
            || !nodup(&g.params)
            || g.out_vars.iter().any(|y| g.params.contains(y))
        {
            return Err("a parameter or `out` variable appears twice".into());
        }
        Ok(())
    }

    /// What a call at a point of type `s` lends the callee `g`, whose parameters `theta`
    /// instantiates (`lendOk`): each global variable it borrows is covered by one this function
    /// borrows, of the same or a stronger mode (`coversCap`, unit U15b); (unit U22a) each range it
    /// may be lent lies, instantiated, inside an argument borrow of this function of the same or a
    /// stronger mode (`lendsFrom`) and misses this function's global variables (`missesGlobs`);
    /// (unit U22b) a range lent read-write misses this function's field words (`missesFields`), and
    /// each lent field matches this function's field at the same address
    /// (`fieldsLent`); or (unit U22c), at a call (`stk`), the range is lent from this function's
    /// stack ([`Fn::stack_range`], [`Fn::stack_fields_lent`]) and the callee is not seen to keep
    /// its address (`Callee::keeps`, a heuristic outside the theorem); and its borrows may be lent
    /// together (`lendSep`). Err completes "the callee `NAME` ...".
    fn lend_ok(&self, s: &Ty, theta: &Subst, c: &Callee, stk: bool) -> R<Result<(), String>> {
        let g = &c.sig;
        let mine: Vec<Glob> = self
            .sig
            .borrow
            .iter()
            .filter_map(|b| glob_cap(b).ok())
            .collect();
        // the callee's borrows, instantiated: (base, length, read-write, a global variable)
        let forget = self.call_drops(s, g, theta)?;
        let mut lent: Vec<(Lin, Lin, bool, Option<Glob>)> = Vec::new();
        for b in &g.borrow {
            if let Ok(x) = glob_cap(b) {
                lent.push((Lin::konst(x.base), Lin::konst(x.len), x.rw, Some(x)));
                if mine.iter().any(|y| y.covers(&x)) {
                    continue;
                }
                let why = if mine.iter().any(|y| y.contains(&x)) {
                    "this function borrows it read-only only; a read-write global variable of the callee needs a read-write one (`global SYM rw`) here".to_string()
                } else if let Some(y) = mine.iter().find(|y| y.meets(&x)) {
                    format!(
                        "this function's global variable {} covers it only in part; one constant-range capability must hold the whole range",
                        y.show()
                    )
                } else {
                    "this function borrows no global variable that holds it; add `global SYM ro|rw` for it to this function's `.ann` (an argument buffer or the stack cannot cover a callee's global variable)".to_string()
                };
                return Ok(Err(format!(
                    "touches a global variable this function does not lend: it borrows {} and {why}",
                    x.show()
                )));
            }
            let Ok((base, len, rw, fields)) = lend_cap(b) else {
                return Ok(Err("borrows a range a call cannot lend".into()));
            };
            let (bb, ll) = (Self::subst_lin(base, theta)?, Self::subst_lin(len, theta)?);
            let what = format!(
                "is lent bytes [{}, {} + {}) {} at the call",
                self.show_lin(&bb),
                self.show_lin(&bb),
                self.show_lin(&ll),
                if rw { "rw" } else { "ro" }
            );
            if let Err(m) =
                self.lends_from_args(s, theta, &bb, &ll, rw, len, fields, &what, forget)?
            {
                // (unit U22c) or from the stack, at a call
                let Some((c0, n)) = self.stack_range(s, &bb, &ll) else {
                    return Ok(Err(m));
                };
                if !stk {
                    return Ok(Err(format!(
                        "{what}, a range of this function's stack: the stack is lent at a call, not at a tail call (the frame is gone at the jump, unit U22c)"
                    )));
                }
                if let Err(m) = self.stack_fields_lent(s, theta, fields, c0, n)? {
                    return Ok(Err(format!(
                        "{what}, a range of this function's stack, {m}"
                    )));
                }
                if let Some(keep) = &c.keeps
                    && !keep
                        .stored
                        .as_ref()
                        .is_some_and(|vs| vs.iter().all(|v| self.nonstack_store(v, theta, c0)))
                {
                    let why = &keep.reason;
                    return Ok(Err(format!(
                        "{what}, a range of this function's stack, and the callee {why}; the address of the stack is not lent to a callee that may keep it (a heuristic, outside the theorem: LEND-1 in docs/isa/trust.md, unit U22c)"
                    )));
                }
            }
            lent.push((bb, ll, rw, None));
        }
        self.lend_sep_msg(s, stk, &lent)
    }

    /// After forgetting, no entry field can supply the callee's inputs.
    fn field_free(g: &Sig) -> bool {
        g.borrow
            .iter()
            .all(|b| matches!(&b.kind, CapKind::Bytes { fields, .. } if fields.is_empty()))
    }

    /// Mirrors Lean callDrops. No stack loan can change an argument field.
    fn call_drops(&self, s: &Ty, g: &Sig, theta: &Subst) -> R<bool> {
        if self.sig.borrow.iter().any(|b| !b.exit_fields().is_empty()) {
            return Ok(false);
        }
        for b in &g.borrow {
            if let Ok((base, len, true, _)) = lend_cap(b) {
                let bb = Self::subst_lin(base, theta)?;
                let ll = Self::subst_lin(len, theta)?;
                if self.stack_range(s, &bb, &ll).is_none()
                    && self.misses_fields(s, &bb, &ll).is_err()
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// (Unit U22a, U22b) The range `[bb, bb + ll)` is lent from an argument borrow (`lendsFrom`,
    /// `missesGlobs`, `missesFields`, `fieldsLent`). Err completes "the callee `NAME` ...".
    #[allow(clippy::too_many_arguments)]
    fn lends_from_args(
        &self,
        s: &Ty,
        theta: &Subst,
        bb: &Lin,
        ll: &Lin,
        rw: bool,
        len: &Lin,
        fields: &BTreeMap<i128, Lin>,
        what: &str,
        forget: bool,
    ) -> R<Result<(), String>> {
        // this function's argument borrows that hold the range, and whether one is read-write
        let mut held = false;
        let mut held_rw = false;
        for y in &self.sig.borrow {
            if super::witness::const_range(y) {
                continue;
            }
            let CapKind::Bytes {
                base: yb,
                len: yl,
                mode,
                ..
            } = &y.kind
            else {
                continue;
            };
            let inside = Formula::le(yb, bb).is_some_and(|f| self.ent(s, &f))
                && Formula::le(&Lin::konst(0), ll).is_some_and(|f| self.ent(s, &f))
                && bb
                    .add(ll)
                    .zip(yb.add(yl))
                    .and_then(|(e, ye)| Formula::le(&e, &ye))
                    .is_some_and(|f| self.ent(s, &f));
            if inside {
                held = true;
                held_rw |= *mode == Mode::Rw;
                if held_rw || !rw {
                    break;
                }
            }
        }
        if !held {
            return Ok(Err(format!(
                "{what}, and no argument borrow of this function is known to hold it (a global variable is not lent, unit U22a; a range of the stack is lent when it is [sp0 + c, sp0 + c + n) with c + n <= 0, at or above the sp at the call, unit U22c)"
            )));
        }
        if rw && !held_rw {
            return Ok(Err(format!(
                "{what}, and only a read-only borrow of this function holds it; a read-write range of the callee needs a read-write one here"
            )));
        }
        for y in &self.sig.borrow {
            if !super::witness::const_range(y) {
                continue;
            }
            let CapKind::Bytes {
                base: zb, len: zl, ..
            } = &y.kind
            else {
                continue;
            };
            if !apart(bb, ll, zb, zl).is_some_and(|f| self.ent(s, &f)) {
                return Ok(Err(format!(
                    "{what}, which is not known to miss this function's global variable bytes [{}, {} + {}) (the bytes of a global variable may change after every step)",
                    self.show_lin(zb),
                    self.show_lin(zb),
                    self.show_lin(zl)
                )));
            }
        }
        if rw && !forget {
            if let Err(m) = self.misses_fields(s, bb, ll) {
                return Ok(Err(format!("{what}, {m}")));
            }
        }
        if let Err(m) = self.fields_lent(s, theta, bb, len, fields)? {
            return Ok(Err(format!("{what}, {m}")));
        }
        Ok(Ok(()))
    }

    /// (`lendSep`) The ranges lent to a callee may be lent together: two global variables are
    /// apart or both read-only, any other two are known to be apart or both read-only.
    fn lend_sep_msg(
        &self,
        s: &Ty,
        stk: bool,
        lent: &[(Lin, Lin, bool, Option<Glob>)],
    ) -> R<Result<(), String>> {
        for (i, x) in lent.iter().enumerate() {
            for y in &lent[i + 1..] {
                if let (Some(gx), Some(gy)) = (&x.3, &y.3) {
                    if !glob_apart(gx, gy) {
                        return Ok(Err(format!(
                            "has a signature a call cannot use: its global variables {} and {} overlap and one of them is read-write, so they cannot be lent together",
                            gx.show(),
                            gy.show()
                        )));
                    }
                    continue;
                }
                // lendApart: entry capabilities are disjoint from the caller's stack.
                let on_stack = |b: &(Lin, Lin, bool, Option<Glob>)| {
                    stk && b.3.is_none() && self.stack_range(s, &b.0, &b.1).is_some()
                };
                if (!x.2 && !y.2)
                    || on_stack(x) != on_stack(y)
                    || apart(&x.0, &x.1, &y.0, &y.1).is_some_and(|f| self.ent(s, &f))
                {
                    continue;
                }
                return Ok(Err(format!(
                    "is lent bytes [{}, {} + {}) and [{}, {} + {}), which are not known to be apart, and one of them is read-write, so they cannot be lent together",
                    self.show_lin(&x.0),
                    self.show_lin(&x.0),
                    self.show_lin(&x.1),
                    self.show_lin(&y.0),
                    self.show_lin(&y.0),
                    self.show_lin(&y.1)
                )));
            }
        }
        Ok(Ok(()))
    }

    /// (Unit U22c, `stackRange`) The range `[b, b + l)` as a range of this function's stack,
    /// `[sp0 + c, sp0 + c + n)`: `b` is `sp0 + c` ([`Fn::off_of`]), `l` the number `n`, and sp here
    /// is `sp0 + d` with `-stack <= d <= c`, `0 <= n` and `c + n <= 0`. Numbers only, no query.
    fn stack_range(&self, s: &Ty, b: &Lin, l: &Lin) -> Option<(i128, i128)> {
        let c = self.off_of(b)?;
        let d = self.off_of(&s.reg(SP)?)?;
        let n = l.konst;
        (l.terms.is_empty() && -self.sig.stack <= d && d <= c && 0 <= n && c + n <= 0)
            .then_some((c, n))
    }

    /// (Unit U22c, `stackFieldsLent`) Each field `{off: int(t)}` of a range lent from the stack at
    /// `sp0 + c`, `n` bytes long, lies inside it, `c + off` is a multiple of 4, and the slot at
    /// `c + off` has the type `t` instantiated, modulo 2^32. Err names the field and what failed.
    fn stack_fields_lent(
        &self,
        s: &Ty,
        theta: &Subst,
        fields: &BTreeMap<i128, Lin>,
        c: i128,
        n: i128,
    ) -> R<Result<(), String>> {
        for (off, t) in fields {
            if off + 4 > n {
                return Ok(Err(format!(
                    "and the callee's field at + {off} does not lie inside it"
                )));
            }
            let at = format!(
                "sp0 {} {}",
                if c + off < 0 { "-" } else { "+" },
                (c + off).abs()
            );
            if (c + off).rem_euclid(4) != 0 {
                return Ok(Err(format!(
                    "and the callee's field at + {off} ({at}) is not 4-aligned"
                )));
            }
            let want = Self::subst_lin(t, theta)?;
            match s.slots.iter().find(|(d, _)| *d == c + off) {
                Some((_, v)) if self.ent_eq(s, v, &want) => {}
                Some((_, v)) => {
                    return Ok(Err(format!(
                        "and the callee's field at + {off} is {}, but this function's slot at {at} is {} (mod 2^32)",
                        self.show_lin(&want),
                        self.show_lin(v)
                    )));
                }
                None => {
                    return Ok(Err(format!(
                        "and the callee's field at + {off} ({}) is at {at}, where this function has no slot (a word it stored there with a known type) to lend it (unit U22c)",
                        self.show_lin(&want)
                    )));
                }
            }
        }
        Ok(Ok(()))
    }

    /// (Unit U22c, `keptSlot`) The slot at `sp0 + p` survives a call that lends `g` its borrows:
    /// it misses every range lent read-write from the stack ([`Fn::stack_range`]), as numbers.
    fn kept_slot(&self, s: &Ty, g: &Sig, theta: &Subst, p: i128) -> R<bool> {
        for b in &g.borrow {
            let Ok((base, len, rw, _)) = lend_cap(b) else {
                continue;
            };
            if !rw {
                continue;
            }
            let (bb, ll) = (Self::subst_lin(base, theta)?, Self::subst_lin(len, theta)?);
            if let Some((c, n)) = self.stack_range(s, &bb, &ll) {
                if !(p + 4 <= c || c + n <= p) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// (Unit U22c, docs/rv32/u22-callee-cap-design.md question 4) Why this function, once checked,
    /// may keep the address of a range it is lent after it returns: a store, outside its own stack,
    /// of a word whose type mentions a variable of the base of one of its borrows. A heuristic over
    /// the record, not part of the theorem (LEND-1 in docs/isa/trust.md): a word with no type is not
    /// looked at. `None` when none is seen.
    pub fn keeps_borrow(&self, code: &Code) -> Option<String> {
        self.keeps_borrow_in(code.into()).map(|k| k.reason)
    }

    // LEND-1 only: follow an immediate word reload back through a unique
    // fall-through path to a known field. Do not reintroduce a field type
    // into the certificate. Stop at any possible overlap, merge or call.
    fn retained_reload(&self, code: FunctionCode<'_>, k: usize, src: u8) -> Option<Lin> {
        if code.frame.is_some() || self.start != 0 || src == 0 {
            return None;
        }
        let previous = |target: usize| {
            if target == 0 {
                return None;
            }
            let mut pred = None;
            for (i, ty) in &self.types {
                let d = code.fetch(*i)?;
                match effect(&d.instr) {
                    Effect::Jump(off) | Effect::Branch(_, _, _, off) => {
                        if target_of(self.entry, self.size, *i, off) == Some(target) {
                            return None;
                        }
                        if matches!(d.instr, Instr::Jal(..)) {
                            continue;
                        }
                    }
                    Effect::Ret => continue,
                    Effect::Reject => return None,
                    _ => (),
                }
                if i.checked_add(usize::from(d.len) / 2)? == target {
                    if pred.is_some() {
                        return None;
                    }
                    pred = Some((*i, ty, d.instr));
                }
            }
            pred
        };
        let (mut at, load, Instr::Load(LdOp::Lw, rd, rs, off)) = previous(k)? else {
            return None;
        };
        if rd.0 != src {
            return None;
        }
        let addr = load.reg(rs.0)?.add_const(i128::from(off.signed()))?;
        if !addr.vars().all(|x| self.sig.params.contains(&x)) {
            return None;
        }
        loop {
            let (i, ty, instr) = previous(at)?;
            match instr {
                Instr::Branch(..) => (),
                Instr::Store(_, base, _, off) => {
                    let dst = ty.reg(base.0)?.add_const(i128::from(off.signed()))?;
                    if dst.terms != addr.terms {
                        return None;
                    }
                    let delta = dst.konst.checked_sub(addr.konst)?.rem_euclid(TWO32);
                    if !(4..=TWO32 - 4).contains(&delta) {
                        return None;
                    }
                }
                _ => return None,
            }
            if !ty.fields_dropped {
                return self.field_ty(ty, &addr);
            }
            at = i;
        }
    }

    pub(super) fn keeps_borrow_in(&self, code: FunctionCode<'_>) -> Option<Retention> {
        let mut reason = None;
        let mut stored = Vec::new();
        // The exception needs an account of every live external store. Keep
        // the original screen for records with no observed address store.
        let mut precise = self.callees.iter().all(|c| c.keeps.is_none());
        let vars: BTreeSet<Var> = self
            .sig
            .borrow
            .iter()
            .filter_map(|b| match &b.kind {
                CapKind::Bytes { base, .. } if !super::witness::const_range(b) => Some(base),
                _ => None,
            })
            .flat_map(|e| e.vars().collect::<Vec<_>>())
            .collect();
        if vars.is_empty() {
            return None;
        }
        for (k, s) in &self.types {
            let Some(d) = code.fetch(*k) else {
                continue;
            };
            let Instr::Store(_, rs1, rs2, off) = d.instr else {
                continue;
            };
            let own = s
                .reg(rs1.0)
                .and_then(|e| e.add_const(i128::from(off.signed())))
                .is_some_and(|a| self.off_of(&a).is_some());
            if own {
                continue;
            }
            let value = s.reg(rs2.0);
            if value.as_ref().is_some_and(|v| v.terms.is_empty()) || self.dead(s) {
                continue;
            }
            if let Some(v) = value {
                if v.vars().any(|x| vars.contains(&x)) {
                    reason.get_or_insert_with(|| format!(
                        "stores {} at {:#010x}, a word that holds the address of a range it borrows",
                        reg_name(rs2.0),
                        self.entry.wrapping_add((2 * *k) as u32)
                    ));
                }
                stored.push((*k, rs2.0, v));
            } else {
                precise = false;
            }
        }
        reason.map(|reason| Retention {
            reason,
            stored: precise.then(|| {
                stored
                    .into_iter()
                    .map(|(k, src, v)| {
                        if v.vars().all(|x| vars.contains(&x)) {
                            v
                        } else {
                            self.retained_reload(code, k, src).unwrap_or(v)
                        }
                    })
                    .collect()
            }),
        })
    }

    // Accept only a direct cursor into a distinct, nonempty caller borrow.
    // Its one-past value can touch the stack bottom, never an interior loan.
    fn nonstack_store(&self, v: &Lin, theta: &Subst, loan: i128) -> bool {
        let Some(x) = v.vars().next() else {
            return false;
        };
        if v.terms.len() != 1 || v.coef(x) != 1 || v.konst < 0 {
            return false;
        }
        let Some(actual) = theta.get(&x) else {
            return false;
        };
        self.sig.borrow.iter().any(|b| {
            let Ok((base, len, _, _)) = lend_cap(b) else {
                return false;
            };
            base == actual
                && len.terms.is_empty()
                && len.konst > 0
                && (v.konst < len.konst || (v.konst == len.konst && loan > -self.sig.stack))
        })
    }

    /// (Unit U22b) The range `[b, b + l)` misses the 4 bytes of every word field of this function's
    /// borrows (`missesFields`): a callee that may write it leaves the fields as they are. Err names
    /// a field it is not known to miss.
    fn misses_fields(&self, s: &Ty, b: &Lin, l: &Lin) -> Result<(), String> {
        for y in &self.sig.borrow {
            let CapKind::Bytes {
                base: yb, fields, ..
            } = &y.kind
            else {
                continue;
            };
            for off in fields.keys() {
                let at = yb.add_const(*off);
                let ok = at
                    .as_ref()
                    .and_then(|a| apart(b, l, a, &Lin::konst(4)))
                    .is_some_and(|f| self.ent(s, &f));
                if !ok {
                    return Err(format!(
                        "which is read-write and is not known to miss this function's field word at {} + {off} (this call must preserve the caller's fields)",
                        self.show_lin(yb)
                    ));
                }
            }
        }
        Ok(())
    }

    /// (Unit U22b, `fieldsLent`) Each field `{off: int(t)}` of a range lent to the callee, at `b`
    /// instantiated (`len` not yet), lies inside it, is 4-aligned, and at its address this function
    /// has a field ([`Fn::field_ty`]) whose type is `t` instantiated, modulo 2^32. Err names the
    /// field and what failed.
    fn fields_lent(
        &self,
        s: &Ty,
        theta: &Subst,
        b: &Lin,
        len: &Lin,
        fields: &BTreeMap<i128, Lin>,
    ) -> R<Result<(), String>> {
        let ll = Self::subst_lin(len, theta)?;
        for (off, t) in fields {
            let inside = Formula::le(&Lin::konst(off + 4), &ll).is_some_and(|f| self.ent(s, &f));
            if !inside {
                return Ok(Err(format!(
                    "and the callee's field at + {off} is not known to lie inside it"
                )));
            }
            let Some(at) = b.add_const(*off) else {
                return Ok(Err(format!(
                    "and the address of the callee's field at + {off} overflows"
                )));
            };
            if !self.ent(s, &Formula::Dvd(4, at.clone())) {
                return Ok(Err(format!(
                    "and the callee's field at + {off} ({}) is not known to be 4-aligned",
                    self.show_lin(&at)
                )));
            }
            let want = Self::subst_lin(t, theta)?;
            match self.field_ty(s, &at) {
                Some(v) if self.ent_eq(s, &v, &want) => {}
                Some(v) => {
                    return Ok(Err(format!(
                        "and the callee's field at + {off} is {}, but this function's field at {} is {} (mod 2^32)",
                        self.show_lin(&want),
                        self.show_lin(&at),
                        self.show_lin(&v)
                    )));
                }
                None => {
                    return Ok(Err(format!(
                        "and the callee's field at + {off} ({}) is at {}, where this function has no field to lend it (a field of a lent range is the caller's field at the same address, unit U22b)",
                        self.show_lin(&want),
                        self.show_lin(&at)
                    )));
                }
            }
        }
        Ok(Ok(()))
    }

    /// (Unit U22b, `fieldInst`) The value of the callee's parameter `y` that no `in` register gives:
    /// this function's field ([`Fn::field_ty`]) at the address of the first field of the callee
    /// whose type is `int(y)` and where this function has one, the callee's base instantiated by
    /// `theta0`, the values the `in` registers give; or (unit U22c) the slot there
    /// ([`Fn::slot_ty`]). Not trusted: [`Fn::fields_lent`] and [`Fn::stack_fields_lent`] check every
    /// field of the callee.
    fn field_inst(&self, s: &Ty, g: &Sig, theta0: &Subst, y: Var) -> Option<Lin> {
        g.borrow.iter().find_map(|b| match &b.kind {
            CapKind::Bytes {
                base, fields, u8s, ..
            } => fields.iter().chain(u8s.iter()).find_map(|(off, t)| {
                if t.as_var() != Some(y) {
                    return None;
                }
                let at = base.subst_all(theta0)?.add_const(*off)?;
                (!s.fields_dropped)
                    .then(|| self.field_ty(s, &at))
                    .flatten()
                    .or_else(|| self.slot_ty(s, &at))
            }),
            CapKind::Token(_) => None,
        })
    }

    /// The values of the callee's parameters (`callInst`): the type of the register that its `in`
    /// clause gives as `int(y)`, or (unit U22b) this function's field ([`Fn::field_inst`]). Err
    /// names the parameter that has none.
    fn call_inst(&self, s: &Ty, g: &Sig) -> Result<Subst, String> {
        let by_reg = |y: &Var| {
            g.ins
                .iter()
                .find(|(_, e)| e.as_var() == Some(*y))
                .map(|(r, _)| (r.0, s.reg(r.0)))
        };
        let theta0: Subst = g
            .params
            .iter()
            .filter_map(|y| by_reg(y).and_then(|(_, e)| e).map(|e| (*y, e)))
            .collect();
        let mut theta = Subst::new();
        for y in &g.params {
            let name = || {
                g.src_names
                    .get(y)
                    .cloned()
                    .unwrap_or_else(|| format!("v{}", y.0))
            };
            if let Some(e) = theta0.get(y) {
                theta.insert(*y, e.clone());
                continue;
            }
            if let Some(e) = self.field_inst(s, g, &theta0, *y) {
                theta.insert(*y, e);
                continue;
            }
            return Err(match by_reg(y) {
                Some((r, _)) => format!(
                    "{} carries the callee's parameter `{}` and has no type here",
                    reg_name(r),
                    name()
                ),
                None => format!(
                    "the callee's parameter `{}` is not given by an `in` register as `int({})`, nor by a field of this function at the address of a field of the callee of type `int({})` (unit U22b)",
                    name(),
                    name(),
                    name()
                ),
            });
        }
        Ok(theta)
    }

    /// The stack at a call: sp is 16-aligned, not above `sp0`, and the callee's stack (`stack`
    /// bytes below it) lies inside this function's (`callStackOk`). Err names what failed.
    fn call_stack_ok(&self, s: &Ty, g: &Sig) -> Result<(), String> {
        let (Some(x), Some(es)) = (self.sp_var(), s.reg(SP)) else {
            return Err("sp has no type".into());
        };
        let s1 = s.add_facts(self.sp_facts());
        let vx = Lin::var(x);
        let fits = vx
            .add_const(-self.sig.stack)
            .and_then(|l| l.add_const(g.stack))
            .and_then(|l| Formula::le(&l, &es));
        if !fits.is_some_and(|f| self.ent(&s1, &f)) {
            return Err(format!(
                "the callee's stack ({} bytes below the current sp) is not known to fit in this function's `stack {}`",
                g.stack, self.sig.stack
            ));
        }
        if !Formula::le(&es, &vx).is_some_and(|f| self.ent(&s1, &f)) {
            return Err("sp is not known to be at or below the entry sp".into());
        }
        if !self.ent(&s1, &Formula::Dvd(16, es)) {
            return Err("sp is not known to be a multiple of 16 at the call".into());
        }
        Ok(())
    }

    /// The type after a call returns (`afterCall`): the callee's `out` registers have its types
    /// (its `out` variables renamed to fresh ones), sp, gp, tp and s0 to s11 keep theirs, the
    /// exit constraint is a fact, the slots stay but (unit U22c) those a range lent read-write
    /// from the stack meets ([`Fn::kept_slot`]).
    fn after_call(&self, s: &Ty, g: &Sig, theta: &Subst) -> R<Ty> {
        let x = self.fresh_at(s).0;
        let mut rho = theta.clone();
        for (i, y) in g.out_vars.iter().enumerate() {
            rho.entry(*y).or_insert_with(|| Lin::var(Var(x + i as u32)));
        }
        let mut regs: Vec<(u8, Lin)> = Vec::new();
        for (r, e) in &g.outs {
            regs.push((r.0, Self::subst_lin(e, &rho)?));
        }
        regs.extend(
            s.regs
                .iter()
                .filter(|(r, _)| KEPT[1..].contains(r))
                .cloned(),
        );
        let post = Self::subst_formula(&Formula::and(g.post.clone()), &rho)?;
        let mut facts = vec![post];
        facts.extend(s.facts.iter().cloned());
        let mut slots = Vec::new();
        for p in &s.slots {
            if self.kept_slot(s, g, theta, p.0)? {
                slots.push(p.clone());
            }
        }
        Ok(Ty {
            regs,
            facts,
            slots,
            fields_dropped: s.fields_dropped || self.call_drops(s, g, theta)?,
            saved_word: None,
        })
    }

    /// The type after the call instruction `i` at point `k` of type `s`, if the call is allowed
    /// (`callAfter`): the target is a callee of the table, at an even address, in a region apart
    /// from this function's except for the fixed flush helpers. Its signature passes `calleeSigOk`,
    /// its `in` registers have the requested types, its entry constraint follows, and the stack fits. With `side`
    /// false only what the type after the call needs is looked for (the record builder).
    fn call_after(&self, k: usize, s: &Ty, i: &Instr, side: bool) -> R<Ty> {
        let bad = |m: String| Reject::at(Rule::Call, k, m);
        let t = self
            .call_target(k, s, i)
            .map_err(|m| bad(format!("cannot resolve an indirect call: {m}")))?;
        let Some(c) = self.callees.iter().find(|c| c.entry == t) else {
            return Err(bad(self.outside_msg(t)));
        };
        let g = &c.sig;
        if s.fields_dropped && s.saved_word.is_none() && !Self::field_free(g) {
            return Err(Reject::at(
                Rule::Call,
                k,
                "call after entry fields were forgotten",
            ));
        }
        let theta = self.call_inst(s, g).map_err(bad)?;
        if !side {
            return self.after_call(s, g, &theta);
        }
        Self::callee_sig_ok(g).map_err(|m| {
            bad(format!(
                "the callee `{}` has a signature a call cannot use: {m}",
                c.name
            ))
        })?;
        self.lend_ok(s, &theta, c, true)?
            .map_err(|m| bad(format!("the callee `{}` {m}", c.name)))?;
        if g.no_return() {
            return Err(bad(format!(
                "the callee `{}` never returns (its exit constraint is false); a call to it is refused",
                c.name
            )));
        }
        self.partial_callee_ok(c).map_err(bad)?;
        self.callee_stops_ok(c).map_err(bad)?;
        if t % 2 != 0 {
            return Err(bad(format!("the call target {t:#010x} is odd")));
        }
        // Check both possible link PCs, as in Lean's width-independent Fn.callDomOk.
        let dom = self.dom();
        let shared = self.rom_frame().is_some()
            && !dom_mem(&dom, t)
            && dom_mem(&c.dom, t)
            && !dom_mem(&c.dom, self.pc_of(k + 1))
            && !dom_mem(&c.dom, self.pc_of(k + 2));
        let apart = dom.iter().enumerate().all(|(i, &(b, n))| {
            c.dom.iter().all(|&(b2, n2)| {
                if shared && i != 0 && super::rom::shared_helpers((b, n), (b2, n2)) {
                    return true;
                }
                u64::from(b) + n <= 1 << 32
                    && u64::from(b2) + n2 <= 1 << 32
                    && (u64::from(b) + n <= u64::from(b2) || u64::from(b2) + n2 <= u64::from(b))
            })
        });
        if !apart {
            return Err(bad(format!(
                "the code of the callee `{}` overlaps this function's",
                c.name
            )));
        }
        for (r, e) in &g.ins {
            let want = Self::subst_lin(e, &theta)?;
            match s.reg(r.0) {
                Some(v) if self.ent_eq(s, &v, &want) => {}
                Some(v) => {
                    return Err(bad(format!(
                        "{} is {} at the call, the callee `{}` needs {} (mod 2^32){}",
                        reg_name(r.0),
                        self.show_lin(&v),
                        c.name,
                        self.show_lin(&want),
                        kept_in_hint(r.0)
                    )));
                }
                None => {
                    return Err(bad(format!(
                        "{} has no type at the call, the callee `{}` needs {}",
                        reg_name(r.0),
                        c.name,
                        self.show_lin(&want)
                    )));
                }
            }
        }
        let pre = Self::subst_formula(&Formula::and(g.pre.clone()), &theta)?;
        let mut call_facts = self.sp_facts();
        call_facts.extend(self.stack_global_facts());
        let facts = s.add_facts(call_facts);
        if !self.ent(&facts, &pre)
            && !self.sp_var().is_some_and(|sp| {
                let mut bottom = Lin::var(sp);
                bottom.konst = -self.sig.stack;
                self.sig.stack > 0
                    && self.sig.borrow.iter().any(|b| {
                        let Ok((base, len, _, _)) = lend_cap(b) else {
                            return false;
                        };
                        len.terms.is_empty()
                            && len.konst > 0
                            && self::apart(&bottom, &Lin::konst(self.sig.stack), base, len)
                                .is_some_and(|p| self.ent(&facts.add_facts(vec![p]), &pre))
                    })
            })
        {
            return Err(bad(format!(
                "the callee `{}`'s entry constraint {} does not follow at the call",
                c.name,
                self.show_formula(&pre)
            )));
        }
        self.call_stack_ok(s, g).map_err(bad)?;
        self.after_call(s, g, &theta)
    }

    /// The successors of the instruction `d` at point `k` (type `s`) with the types after it
    /// (`succs`). With `side` false the side condition of a load is not checked: the record
    /// builder uses that to still produce a record that the checker then rejects.
    pub fn succs(&self, k: usize, s: &Ty, d: &Decoded, side: bool) -> R<Vec<(usize, Ty)>> {
        self.succs_with_frame(k, s, d, side, None)
    }

    pub(super) fn succs_with_frame(
        &self,
        k: usize,
        s: &Ty,
        d: &Decoded,
        side: bool,
        frame_target: Option<usize>,
    ) -> R<Vec<(usize, Ty)>> {
        if let Some(j) = frame_target {
            if self.size == FILL_LIMIT {
                let (reg, value) = if k == 75 {
                    (13, 0x4003_682c)
                } else {
                    (1, 0x4003_6828)
                };
                if s.reg(reg).and_then(|e| e.as_const()) != Some(value) {
                    return Err(Reject::at(
                        Rule::Target,
                        k,
                        "the ROM memset prefix needs its exact target and link",
                    ));
                }
                return Ok(vec![(
                    j,
                    if k == 75 {
                        s.set_reg(1, Lin::konst(0x4003_6828))
                    } else {
                        s.clone()
                    },
                )]);
            }
            let link = i128::from(self.entry + 4);
            return if k == 0 {
                Ok(vec![(j, s.set_reg(5, Lin::konst(link)))])
            } else if s.reg(5).and_then(|e| e.as_const()) == Some(link) {
                Ok(vec![(j, s.clone())])
            } else {
                Err(Reject::at(
                    Rule::Target,
                    k,
                    "t0 does not hold the return address of the ROM save helper",
                ))
            };
        }
        let next = k + usize::from(d.len) / 2;
        // no instruction writes gp: interrupt handlers address global variables from it
        if side && effect(&d.instr).writes_gp() {
            return Err(Reject::at(
                Rule::Gp,
                k,
                format!(
                    "`{}` writes gp; gp is never written (interrupt handlers address global variables from it)",
                    d.instr.asm(self.pc_of(k))
                ),
            ));
        }
        match effect(&d.instr) {
            Effect::Write(rd, form) if rd == SP => {
                // sp is only written with `sp0 + d`, `-stack <= d <= 0`; the slots below it go
                let bad = |m: String| Reject::at(Rule::Sp, k, m);
                // without the side conditions the record is still made (and then refused)
                let lax = || Ok(vec![(next, self.write_ty(s, rd, form))]);
                let Some(e) = form_ty(s, form) else {
                    if !side {
                        return lax();
                    }
                    return Err(bad(
                        "sp is written with a value that is not a linear form of the types here"
                            .into(),
                    ));
                };
                let Some(c) = self.off_of(&e) else {
                    if !side {
                        return lax();
                    }
                    return Err(bad(format!(
                        "sp would be {}, which is not the entry sp plus an offset",
                        self.show_lin(&e)
                    )));
                };
                if !(-self.sig.stack <= c && c <= 0) {
                    if !side {
                        return lax();
                    }
                    return Err(bad(format!(
                        "sp would be {} below the entry sp; the signature allows `stack {}`, and sp never rises above its entry value",
                        -c, self.sig.stack
                    )));
                }
                let mut t = s.set_reg(rd, e);
                t.slots.retain(|(d, _)| c <= *d);
                Ok(vec![(next, t)])
            }
            Effect::Write(rd, form) => Ok(vec![(next, self.write_ty(s, rd, form))]),
            Effect::Branch(op, rs1, rs2, off) => {
                let Some(j) = target_of(self.pc_of(0), self.size, k, off) else {
                    return Err(Reject::at(
                        Rule::Target,
                        k,
                        format!(
                            "the branch target {:#010x} is not a parcel of the function",
                            self.pc_of(k).wrapping_add(off as u32)
                        ),
                    ));
                };
                let (taken, fall) = br_facts(s, op, rs1, rs2);
                Ok(vec![(j, s.add_facts(taken)), (next, s.add_facts(fall))])
            }
            Effect::Jump(off) => match target_of(self.pc_of(0), self.size, k, off) {
                Some(j) => Ok(vec![(j, s.clone())]),
                None => Err(Reject::at(
                    Rule::Target,
                    k,
                    format!(
                        "the jump target {:#010x} is not a parcel of the function",
                        self.pc_of(k).wrapping_add(off as u32)
                    ),
                )),
            },
            Effect::Load(op, rd, rs1, off) => {
                let Some(a) = s.reg(rs1) else {
                    return Err(Reject::at(
                        Rule::Load,
                        k,
                        format!("{} has no type, so the address is unknown", reg_name(rs1)),
                    ));
                };
                let e = a
                    .add_const(i128::from(off))
                    .ok_or_else(|| Reject::at(Rule::Load, k, "overflow"))?;
                if rd == SP {
                    if !side {
                        return Ok(vec![(next, self.write_ty(s, rd, Form::Any))]);
                    }
                    return Err(Reject::at(
                        Rule::Sp,
                        k,
                        "sp is loaded, so it is not the entry sp plus an offset",
                    ));
                }
                // `loadOk`, then `stackOk`, then `ioLoadOk` (U14b), in Lean's order
                let heap = self.load_ok(s, &e, op.width());
                if heap.is_ok() {
                    let v = self.field_load_ty(s, op, &e);
                    return Ok(vec![(next, self.load_ty_of(s, op, rd, v))]);
                }
                let why = match self.stack_ok(s, &e, op.width()) {
                    Ok(()) => return Ok(vec![(next, self.load_ty(s, op, rd, &e))]),
                    Err(why) => why,
                };
                match self.io_load_ok(s, &e, op.width()) {
                    Ok(()) => Ok(vec![(next, self.write_ty(s, rd, Form::Any))]),
                    Err(io) => {
                        if side {
                            let mut msg = self.access_msg(heap, why);
                            if let Some(io) = io {
                                msg.push_str("; and it is not a word of the peripheral window: ");
                                msg.push_str(&io);
                            }
                            Err(Reject::at(Rule::Load, k, msg))
                        } else {
                            Ok(vec![(next, self.write_ty(s, rd, Form::Any))])
                        }
                    }
                }
            }
            Effect::Store(op, rs1, rs2, off) => {
                let Some(a) = s.reg(rs1) else {
                    return Err(Reject::at(
                        Rule::Store,
                        k,
                        format!("{} has no type, so the address is unknown", reg_name(rs1)),
                    ));
                };
                let e = a
                    .add_const(i128::from(off))
                    .ok_or_else(|| Reject::at(Rule::Store, k, "overflow"))?;
                let heap = self.store_ok(s, &e, op.width());
                if heap.is_ok()
                    || (self.sig.borrow.iter().all(|b| b.exit_fields().is_empty())
                        && self.borrowed_store(s, &e, op.width(), true).is_ok())
                {
                    let mut t = s.clone();
                    t.fields_dropped |= heap.is_err();
                    t.saved_word = None;
                    if t.fields_dropped
                        && op.width() == 4
                        && let Some(v) = s.reg(rs2)
                        && v.vars().all(|x| self.sig.params.contains(&x))
                        && self.sig.borrow.iter().any(|b| {
                            matches!(&b.kind,
                            CapKind::Bytes {base, fields, mode: Mode::Rw, ..}
                            if fields.keys().any(|off| base.add_const(*off).as_ref() == Some(&e)))
                        })
                    {
                        t.saved_word = Some((e, v));
                    }
                    return Ok(vec![(next, t)]);
                }
                // `storeOk`, then `stackOk`, then `ioStoreOk` (U14c), in Lean's order
                let why = match self.stack_ok(s, &e, op.width()) {
                    Ok(()) => {
                        let mut t = s.clone();
                        t.slots = self.slots_after(s, &e, op.width(), s.reg(rs2));
                        return Ok(vec![(next, t)]);
                    }
                    Err(why) => why,
                };
                match self.io_store_ok(s, &e, op.width()) {
                    Ok(()) => Ok(vec![(
                        next,
                        Ty {
                            saved_word: None,
                            ..s.clone()
                        },
                    )]),
                    Err(io) => {
                        if side {
                            let mut msg = self.access_msg(heap, why);
                            if let Some(io) = io {
                                msg.push_str(
                                    "; and it is not a word of the peripheral window a store may write: ",
                                );
                                msg.push_str(&io);
                            }
                            Err(Reject::at(Rule::Store, k, msg))
                        } else {
                            Ok(vec![(next, s.clone())])
                        }
                    }
                }
            }
            Effect::Call => Ok(vec![(next, self.call_after(k, s, &d.instr, side)?)]),
            Effect::Auipc(rd, imm) => {
                if rd == SP {
                    if !side {
                        return Ok(vec![(next, self.write_ty(s, rd, Form::Any))]);
                    }
                    return Err(Reject::at(
                        Rule::Sp,
                        k,
                        "sp is written by auipc, so it is not the entry sp plus an offset",
                    ));
                }
                let v = self.pc_of(k).wrapping_add(imm << 12);
                Ok(vec![(next, s.set_reg(rd, Lin::konst(i128::from(v))))])
            }
            Effect::Ret => Err(Reject::at(Rule::Profile, k, "a return has no successor")),
            Effect::Reject => {
                if let Some(points) = self.indirect_points(s, &d.instr) {
                    return Ok(points.into_iter().map(|j| (j, s.clone())).collect());
                }
                if let Some(r) = self.unsupported_link(k, &d.instr) {
                    return Err(r);
                }
                let asm = d.instr.asm(self.pc_of(k));
                Err(Reject::at(
                    Rule::Profile,
                    k,
                    match csr_refusal(&d.instr) {
                        Some(why) => format!("`{asm}` is outside the profile: {why}"),
                        None => format!(
                            "`{asm}` is outside the profile (addi, add, slli, srli, sltiu, mul, mulh, auipc, loads, stores, branches, jal x0, ret, calls: jal ra, jalr ra, and CSR instructions within csrRead and csrWrite)"
                        ),
                    },
                ))
            }
        }
    }

    /// The kept registers hold their entry values (`keptOk`), at `what` (the return or a tail
    /// call); a failure is under `rule`.
    fn kept_ok(&self, k: usize, s: &Ty, rule: Rule, what: &str) -> R<()> {
        let bad = |m: String| Reject::at(rule, k, m);
        for (r, x) in &self.reg_var {
            match s.reg(*r) {
                None => {
                    return Err(bad(format!(
                        "{} has no type at {what} (it must hold its entry value)",
                        reg_name(*r)
                    )));
                }
                Some(e) => {
                    if !self.ent_eq(s, &e, &Lin::var(*x)) {
                        return Err(bad(format!(
                            "{} is {} at {what}, not its entry value",
                            reg_name(*r),
                            self.show_lin(&e)
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    /// The exit (`exitOk`): the `out` registers and the exit constraint hold under an
    /// instantiation of the `out` variables, at `what`; a failure is under `rule`.
    fn exit_ok(&self, k: usize, s: &Ty, rule: Rule, what: &str) -> R<()> {
        let bad = |m: String| Reject::at(rule, k, m);
        let post = Formula::and(self.sig.post.clone());
        let out = Ty {
            regs: self
                .sig
                .outs
                .iter()
                .map(|(r, e)| (r.0, e.clone()))
                .collect(),
            facts: vec![post.clone()],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        };
        let theta = Self::instantiate(s, &out, &self.sig.out_vars);
        for (r, e) in &self.sig.outs {
            let want = Self::subst_lin(e, &theta)?;
            match s.reg(r.0) {
                None => {
                    return Err(bad(format!(
                        "the `out` register {} has no type at {what}",
                        reg_name(r.0)
                    )));
                }
                Some(v) => {
                    if !self.ent_eq(s, &v, &want) {
                        return Err(bad(format!(
                            "the `out` register {} is {} at {what}, the signature says {}",
                            reg_name(r.0),
                            self.show_lin(&v),
                            self.show_lin(&want)
                        )));
                    }
                }
            }
        }
        let goal = Self::subst_formula(&post, &theta)?;
        if !self.ent(s, &goal) {
            return Err(bad(format!(
                "the exit constraint {} does not follow at {what}",
                self.show_formula(&goal)
            )));
        }
        Ok(())
    }

    /// The return check (`retOk`): the kept registers hold their entry values, and the exit holds.
    fn ret_ok(&self, k: usize, s: &Ty) -> R<()> {
        if s.fields_dropped && self.sig.borrow.iter().any(|b| !b.exit_fields().is_empty()) {
            return Err(Reject::at(
                Rule::Ret,
                k,
                "exit requires forgotten entry fields",
            ));
        }
        self.kept_ok(k, s, Rule::Ret, "the return")?;
        self.exit_ok(k, s, Rule::Ret, "the return")
    }

    /// The instruction is a jump without link out of the function: `jal x0` to an address that is
    /// not a parcel of the function, or `jalr x0` other than the return. Only these are checked
    /// as tail calls (`tailOk` also accepts nothing else that the other rules refuse).
    fn tail_shaped(&self, k: usize, i: &Instr) -> bool {
        match *i {
            Instr::Jal(rd, off) => {
                rd.0 == 0 && target_of(self.pc_of(0), self.size, k, off.signed()).is_none()
            }
            Instr::Jalr(rd, rs1, off) => rd.0 == 0 && !(rs1.0 == 1 && off.signed() == 0),
            _ => false,
        }
    }

    /// A tail call (`tailOk`, unit U12): a jump without link to a callee of the table, which
    /// returns to this function's caller. At the jump the kept registers hold their entry values
    /// (the frame is torn down), the callee's `in` registers and entry constraint hold as at a
    /// call, but (unit U22c) not from the stack, its stack fits in this function's, and this
    /// function's exit follows from the type after the callee returns (without the slots).
    fn tail_ok(&self, k: usize, s: &Ty, i: &Instr) -> R<()> {
        let bad = |m: String| {
            Reject::at(
                Rule::Call,
                k,
                format!("a tail call (a jump without link out of the function): {m}"),
            )
        };
        let t = self.call_target(k, s, i).map_err(bad)?;
        let Some(c) = self.callees.iter().find(|c| c.entry == t) else {
            return Err(bad(self.outside_msg(t)));
        };
        let g = &c.sig;
        if s.fields_dropped && s.saved_word.is_none() && !Self::field_free(g) {
            return Err(bad("tail call after entry fields were forgotten".into()));
        }
        let theta = self.call_inst(s, g).map_err(bad)?;
        Self::callee_sig_ok(g).map_err(|m| {
            bad(format!(
                "the callee `{}` has a signature a call cannot use: {m}",
                c.name
            ))
        })?;
        self.lend_ok(s, &theta, c, false)?
            .map_err(|m| bad(format!("the callee `{}` {m}", c.name)))?;
        if g.no_return() {
            return Err(bad(format!(
                "the callee `{}` never returns (its exit constraint is false); a tail call to it is refused",
                c.name
            )));
        }
        self.partial_callee_ok(c).map_err(bad)?;
        self.callee_stops_ok(c).map_err(bad)?;
        if t % 2 != 0 {
            return Err(bad(format!("the target {t:#010x} is odd")));
        }
        if g.stack > self.sig.stack {
            return Err(bad(format!(
                "the callee `{}` uses `stack {}`, more than this function's `stack {}`; at a tail call the callee's stack is this function's, below the entry sp",
                c.name, g.stack, self.sig.stack
            )));
        }
        for (r, e) in &g.ins {
            let want = Self::subst_lin(e, &theta)?;
            match s.reg(r.0) {
                Some(v) if self.ent_eq(s, &v, &want) => {}
                Some(v) => {
                    return Err(bad(format!(
                        "{} is {} at the jump, the callee `{}` needs {} (mod 2^32){}",
                        reg_name(r.0),
                        self.show_lin(&v),
                        c.name,
                        self.show_lin(&want),
                        kept_in_hint(r.0)
                    )));
                }
                None => {
                    return Err(bad(format!(
                        "{} has no type at the jump, the callee `{}` needs {}",
                        reg_name(r.0),
                        c.name,
                        self.show_lin(&want)
                    )));
                }
            }
        }
        let pre = Self::subst_formula(&Formula::and(g.pre.clone()), &theta)?;
        if !self.ent(s, &pre) {
            return Err(bad(format!(
                "the callee `{}`'s entry constraint {} does not follow at the jump",
                c.name,
                self.show_formula(&pre)
            )));
        }
        let what = format!("the tail call to `{}`", c.name);
        self.kept_ok(k, s, Rule::Call, &what).map_err(|r| {
            Reject::at(
                Rule::Call,
                k,
                format!(
                    "{}: the callee returns to this function's caller, so the frame must be torn down first (sp at the entry sp, ra and the callee-saved registers restored)",
                    r.msg
                ),
            )
        })?;
        let mut s0 = s.clone();
        s0.slots.clear();
        let after = self.after_call(&s0, g, &theta)?;
        self.exit_ok(k, &after, Rule::Call, &what).map_err(|r| {
            Reject::at(
                Rule::Call,
                k,
                format!(
                    "{}: this function's exit must follow from the callee's (`{}`'s `out` registers and exit constraint, and the registers it keeps)",
                    r.msg, c.name
                ),
            )
        })?;
        Ok(())
    }

    /// (Unit U23c, design question 3 (o1)) A `partial` callee only for a `partial` caller
    /// (`Prog.okAS` decides it on the table): a total caller's theorem uses its callees' `MeetsStop`,
    /// a `partial` caller's only their `MeetsP`.
    fn partial_callee_ok(&self, c: &Callee) -> Result<(), String> {
        if c.sig.partial && !self.sig.partial {
            return Err(format!(
                "the callee `{}` is `partial` (its theorem does not say that it returns), so this function must be `partial` too (`#: partial fn ...`): a theorem that says it returns cannot rest on a callee that may not",
                c.name
            ));
        }
        Ok(())
    }

    /// (Unit U23c) The `partial` callees of the table (callees that may not return), by name: a
    /// `partial` caller's run may go on for ever inside one of them.
    pub fn partial_callees(&self) -> Vec<&str> {
        self.callees
            .iter()
            .filter(|c| c.sig.partial)
            .map(|c| c.name.as_str())
            .collect()
    }

    /// (Unit U20c, `Prog.okAS`) A callee's stops are among this function's, and none is in its full
    /// region: a call or tail call to the callee then ends as before, or at one of this function's
    /// stops, outside its region. The record builder puts every callee's stops in the record
    /// (`infer::build_as`), so this fails only for a record made otherwise.
    fn callee_stops_ok(&self, c: &Callee) -> Result<(), String> {
        match c
            .stops
            .iter()
            .find(|(a, _)| !self.stops.iter().any(|(b, _)| b == a) || dom_mem(&self.full_dom(), *a))
        {
            None => Ok(()),
            Some((a, n)) => Err(format!(
                "the callee `{}` may stop at `{n}` ({a:#010x}), which is not one of this function's stops outside its region; a caller's stops hold its callees'",
                c.name
            )),
        }
    }

    /// (Unit U20b, `stopOk`) The stop that the instruction `i` at point `k` (type `s`) calls or
    /// jumps to, if it is one: `jal` or `jalr` that links ra or nothing, to a known address
    /// (`callTarget`) of this function's `stops`, even, outside its full region. The path ends there.
    pub fn stop_at(&self, k: usize, s: &Ty, i: &Instr) -> Option<u32> {
        let linked = match *i {
            Instr::Jal(rd, _) | Instr::Jalr(rd, _, _) => rd.0 == 0 || rd.0 == 1,
            _ => false,
        };
        if !linked {
            return None;
        }
        let t = self.call_target(k, s, i).ok()?;
        (self.stops.iter().any(|(a, _)| *a == t) && t % 2 == 0 && !dom_mem(&self.full_dom(), t))
            .then_some(t)
    }

    /// Check instruction `d` at point `k`, of type `s` (`ruleAt`).
    /// A jump without link out of the function is checked as a tail call (`ruleAt k S d ||
    /// tailOk k S d.instr`; the other rules refuse it). (Unit U20b) A call or jump to a stop ends
    /// the path (`|| stopOk k S d.instr`).
    fn rule_at(&self, k: usize, s: &Ty, d: &Decoded, frame_target: Option<usize>) -> R<()> {
        if self.stop_at(k, s, &d.instr).is_some() {
            return Ok(());
        }
        if frame_target.is_none()
            && self.tail_shaped(k, &d.instr)
            && self.indirect_points(s, &d.instr).is_none()
        {
            return self.tail_ok(k, s, &d.instr);
        }
        match effect(&d.instr) {
            Effect::Ret if frame_target.is_none() => self.ret_ok(k, s),
            _ => {
                for (kp, sp) in self.succs_with_frame(k, s, d, true, frame_target)? {
                    self.edge(Some(k), &sp, kp)?;
                }
                Ok(())
            }
        }
    }

    /// The blocks of the window that the loads and stores of an accepted function may touch,
    /// for the report of `safe check` and `safe prove` (unit U14d; it decides nothing). An access
    /// counts when its rule is the window's (`ioLoadOk`, `ioStoreOk`: not a borrowed range, not
    /// the frame) at a point that is not dead. A constant address names its block; any other
    /// address names every block the facts do not keep its four bytes apart from. The entailments
    /// asked here are not counted in `queries`.
    pub fn io_blocks(&self, code: &Code) -> IoBlocks {
        let asked = self.queries.get();
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for (k, s) in &self.types {
            let Some(d) = fetch(code, *k) else { continue };
            let (rs1, off, w, store) = match effect(&d.instr) {
                Effect::Load(op, _, rs1, off) => (rs1, off, op.width(), false),
                Effect::Store(op, rs1, _, off) => (rs1, off, op.width(), true),
                _ => continue,
            };
            if s.is_bottom() || self.dead(s) {
                continue;
            }
            let Some(e) = s.reg(rs1).and_then(|a| a.add_const(i128::from(off))) else {
                continue;
            };
            let io = if store {
                self.store_ok(s, &e, w).is_err()
                    && self.stack_ok(s, &e, w).is_err()
                    && self.io_store_ok(s, &e, w).is_ok()
            } else {
                self.load_ok(s, &e, w).is_err()
                    && self.stack_ok(s, &e, w).is_err()
                    && self.io_load_ok(s, &e, w).is_ok()
            };
            if !io {
                continue;
            }
            let into = if store { &mut writes } else { &mut reads };
            match e.as_const() {
                Some(c) => into.extend(io_blocks().position(|(_, b, end)| b <= c && c < end)),
                None => into.extend(io_blocks().enumerate().filter_map(|(i, (_, b, end))| {
                    let apart = e.add_const(4).and_then(|t| {
                        Some(Formula::Or(vec![
                            Formula::le(&t, &Lin::konst(b))?,
                            Formula::le(&Lin::konst(end), &e)?,
                        ]))
                    });
                    (!apart.is_some_and(|f| self.ent(s, &f))).then_some(i)
                })),
            }
        }
        self.queries.set(asked);
        let names = |set: BTreeSet<usize>| set.into_iter().map(|i| IO_BLOCKS[i].0).collect();
        IoBlocks {
            reads: names(reads),
            writes: names(writes),
        }
    }

    /// The global variables (the signature's borrows whose base and length are numbers,
    /// `Cap.constRange`) that the loads and stores of an accepted function read and write, for the
    /// report of `safe check` and `safe prove` (unit U15d; it decides nothing). An access counts for
    /// each global it is entailed to lie inside, at a point that is not dead; a store counts only
    /// for read-write ones. A call or tail call is not an access: a callee's own accesses are on
    /// its own line (an assumed callee's are not seen). `names` are the `global` lines' symbols
    /// (`ann::Ann::globals`); a range with no symbol is shown as numbers. The entailments asked
    /// here are not counted in `queries`.
    pub fn globals(&self, code: &Code, names: &[(String, u32, u32)]) -> Globals {
        let asked = self.queries.get();
        let globs: Vec<(Lin, Lin, bool, String)> = self
            .sig
            .borrow
            .iter()
            .filter(|b| super::witness::const_range(b))
            .filter_map(|b| match &b.kind {
                CapKind::Bytes {
                    base, len, mode, ..
                } => {
                    let (lo, n) = (base.konst, len.konst);
                    let name = names
                        .iter()
                        .find(|(_, a, sz)| i128::from(*a) == lo && i128::from(*sz) == n)
                        .map_or_else(
                            || format!("[{lo:#010x}, {:#010x})", lo + n),
                            |(s, _, _)| s.clone(),
                        );
                    Some((base.clone(), len.clone(), *mode == Mode::Rw, name))
                }
                _ => None,
            })
            .collect();
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for (k, s) in &self.types {
            let Some(d) = fetch(code, *k) else { continue };
            let (rs1, off, w, store) = match effect(&d.instr) {
                Effect::Load(op, _, rs1, off) => (rs1, off, op.width(), false),
                Effect::Store(op, rs1, _, off) => (rs1, off, op.width(), true),
                _ => continue,
            };
            if globs.is_empty() || s.is_bottom() || self.dead(s) {
                continue;
            }
            let Some(e) = s.reg(rs1).and_then(|a| a.add_const(i128::from(off))) else {
                continue;
            };
            for (i, (base, len, rw, _)) in globs.iter().enumerate() {
                if store && !rw {
                    continue;
                }
                let inside = Formula::le(base, &e).zip(
                    e.add_const(i128::from(w))
                        .zip(base.add(len))
                        .and_then(|(a, b)| Formula::le(&a, &b)),
                );
                if inside.is_some_and(|(lo, hi)| self.ent(s, &lo) && self.ent(s, &hi)) {
                    if store { &mut writes } else { &mut reads }.insert(i);
                }
            }
        }
        self.queries.set(asked);
        let names = |set: BTreeSet<usize>| set.into_iter().map(|i| globs[i].3.clone()).collect();
        Globals {
            reads: names(reads),
            writes: names(writes),
        }
    }

    /// Check the instruction at point `k` of the image (`instr`): a parcel without a recorded
    /// type has nothing to check, and neither has a point whose type is dead (U11).
    pub fn instr(&self, code: &Code, k: usize) -> R<()> {
        self.instr_in(code.into(), k)
    }

    fn instr_in(&self, code: FunctionCode<'_>, k: usize) -> R<()> {
        match self.ty_at(k) {
            None => Ok(()),
            Some(s) => {
                let r = match code.fetch(k) {
                    Some(d) => self
                        .rule_at(k, s, &d, code.frame_target(self.size, k, &d))
                        .map_err(|r| {
                            if r.rule == Rule::Call {
                                self.indirect_error(code.body, k, s, &d.instr).unwrap_or(r)
                            } else {
                                r
                            }
                        }),
                    None => Err(Reject::at(
                        Rule::Points,
                        k,
                        "the parcels here do not decode to an instruction of the profile",
                    )),
                };
                match r {
                    Err(_) if self.dead(s) => Ok(()),
                    r => r,
                }
            }
        }
    }

    // ---- structure ----

    /// A borrow of the profile (`borrowOk`): an unguarded byte range, read-only or read-write, not
    /// on the heap, over parameters, and (unit U18b) with word fields over parameters that hold at
    /// every point: the exit fields are none or the entry ones, and a constant range (a global
    /// variable, whose bytes may change at any moment) has none. Byte fields (`u8`) are outside.
    fn borrow_ok(&self, b: &crate::sig::SigCap) -> Result<(), String> {
        let params = &self.sig.params;
        if b.guard != Formula::True {
            return Err("a guarded capability is outside the profile".into());
        }
        match &b.kind {
            CapKind::Bytes {
                base,
                len,
                heap,
                fields,
                u8s,
                ..
            } => {
                if *heap || !u8s.is_empty() {
                    return Err(
                        "heap capabilities and byte (`u8`) fields are outside the profile".into(),
                    );
                }
                if b.out_fields
                    .as_ref()
                    .is_some_and(|o| !o.is_empty() && o != fields)
                {
                    return Err("exit fields of a borrow other than its entry fields are outside the profile: a field holds at every point".into());
                }
                if !fields.is_empty() && super::witness::const_range(b) {
                    return Err("a constant range (a global variable, whose bytes may change at any moment) has no fields".into());
                }
                if !fields
                    .values()
                    .all(|e| e.vars().all(|v| params.contains(&v)))
                {
                    return Err("a field may only mention the parameters".into());
                }
                if !base.vars().chain(len.vars()).all(|v| params.contains(&v)) {
                    return Err("a borrowed range may only mention the parameters".into());
                }
                Ok(())
            }
            CapKind::Token(_) => Err("tokens are outside the profile".into()),
        }
    }

    /// (Unit U18b) The 4 bytes of every word field miss the range of every constant-range
    /// capability of the signature (`fieldsOk`), by the global facts alone (the query has an empty
    /// type).
    pub fn fields_ok(&self) -> Result<(), String> {
        let empty = Ty {
            regs: vec![],
            facts: vec![],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        };
        for b in &self.sig.borrow {
            let CapKind::Bytes { base, fields, .. } = &b.kind else {
                continue;
            };
            for off in fields.keys() {
                for g in &self.sig.borrow {
                    if !super::witness::const_range(g) {
                        continue;
                    }
                    let CapKind::Bytes {
                        base: gb, len: gl, ..
                    } = &g.kind
                    else {
                        continue;
                    };
                    let ok = base
                        .add_const(*off)
                        .and_then(|a| apart(&a, &Lin::konst(4), gb, gl))
                        .is_some_and(|f| self.ent(&empty, &f));
                    if !ok {
                        return Err(format!(
                            "the word field at {} + {off} is not known to miss the global variable [{}, {} + {}): its bytes may change after every step, so a field there would not hold",
                            self.show_lin(base),
                            self.show_lin(gb),
                            self.show_lin(gb),
                            self.show_lin(gl)
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// The signature stays inside the profile (`sigOk`), and what the Lean `Sig` cannot say
    /// (a frame, `unsafe`/`extern`).
    pub fn sig_ok(&self) -> Result<(), String> {
        let s = &self.sig;
        let params = &s.params;
        for b in &s.borrow {
            self.borrow_ok(b)?;
        }
        if !s.take.is_empty() || !s.give.is_empty() {
            return Err("take and give are outside the profile".into());
        }
        if s.frame.is_some() {
            return Err("a `frame` clause is outside the profile".into());
        }
        if s.kind != FnKind::Safe {
            return Err("only a safe function is checked".into());
        }
        if !s
            .ins
            .iter()
            .all(|(_, e)| e.vars().all(|v| params.contains(&v)))
        {
            return Err("an `in` type mentions a variable that is not a parameter".into());
        }
        let mut pre_vars = std::collections::BTreeSet::new();
        for f in &s.pre {
            f.vars(&mut pre_vars);
        }
        if !pre_vars.iter().all(|v| params.contains(v)) {
            return Err("the entry `where` mentions a variable that is not a parameter".into());
        }
        let inside = |v: Var| params.contains(&v) || s.out_vars.contains(&v);
        if !s.outs.iter().all(|(_, e)| e.vars().all(inside)) {
            return Err("an `out` type mentions an unbound variable".into());
        }
        let mut post_vars = std::collections::BTreeSet::new();
        for f in &s.post {
            f.vars(&mut post_vars);
        }
        if !post_vars.iter().all(|v| inside(*v)) {
            return Err("the exit `where` mentions an unbound variable".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        if !s
            .out_vars
            .iter()
            .all(|v| seen.insert(*v) && !params.contains(v))
        {
            return Err("the `out` variables must be distinct and not parameters".into());
        }
        Ok(())
    }

    /// The conditions on the record and the entry (`structOk`).
    pub fn struct_ok(&self) -> Result<(), (Rule, String)> {
        self.sig_ok().map_err(|m| (Rule::Sig, m))?;
        self.struct_rest().map_err(|m| (Rule::Struct, m))
    }

    /// `structOk` without `sigOk`.
    fn struct_rest(&self) -> Result<(), String> {
        if self.reg_var.iter().map(|(r, _)| *r).collect::<Vec<_>>() != KEPT {
            return Err("the kept registers are not ra, sp, gp, tp, s0 to s11 in order".into());
        }
        let prot = self.protected_vars();
        let mut seen = std::collections::BTreeSet::new();
        if !prot.iter().all(|v| seen.insert(*v)) {
            return Err("a parameter or kept register's variable appears twice".into());
        }
        if !prot.iter().all(|v| v.0 < self.fresh) {
            return Err("a protected variable is not below `fresh`".into());
        }
        if self.sig.out_vars.iter().any(|y| prot.contains(y)) {
            return Err("an `out` variable is also a parameter".into());
        }
        for l in &self.loops {
            if !(l.head <= l.last && l.last < self.size) {
                return Err(format!(
                    "the loop at offset {:#x} is out of range",
                    2 * l.head
                ));
            }
            if !l.meas.vars().all(|v| v.0 < self.fresh) {
                return Err("a measure mentions a variable not below `fresh`".into());
            }
        }
        for (i, kk) in self.loops.iter().enumerate() {
            for l in &self.loops[i + 1..] {
                if !(kk.head < l.head && (kk.last < l.head || l.last <= kk.last)) {
                    return Err(format!(
                        "the loops at offsets {:#x} and {:#x} are neither nested nor apart",
                        2 * kk.head,
                        2 * l.head
                    ));
                }
            }
        }
        if self.start != 0 && (!self.sig.partial || self.rom_frame().is_some()) {
            return Err("a nonzero start requires a partial non-frame function".into());
        }
        if self.entry % 2 != 0 {
            return Err("the entry is not 2-aligned".into());
        }
        if 2 * self.size >= 1usize << 32 && self.size != FILL_LIMIT {
            return Err("the function does not fit the address space".into());
        }
        Ok(())
    }

    /// The parcel indices at which the instructions start, found by decoding from parcel 0
    /// (`starts`). An error identifies the parcel that fails to decode or overruns `size`.
    pub fn starts(&self, code: &Code) -> Result<Vec<usize>, (usize, String)> {
        self.starts_in(code.into())
    }

    fn starts_in(&self, code: FunctionCode<'_>) -> Result<Vec<usize>, (usize, String)> {
        Ok(code
            .instructions(self.size)?
            .into_iter()
            .map(|(k, _)| k)
            .collect())
    }

    /// The recorded points are exactly the starts of the decoded instructions (`pointsOk`).
    pub fn points_ok(&self, code: &Code) -> R<()> {
        self.points_ok_in(code.into())
    }

    fn points_ok_in(&self, code: FunctionCode<'_>) -> R<()> {
        if self.rom_frame().is_some() != code.frame.is_some() {
            return Err(Reject::plain(
                Rule::Points,
                "the ROM frame record requires the matching save and restore segments",
            ));
        }
        let starts = self
            .starts_in(code)
            .map_err(|(k, m)| Reject::at(Rule::Points, k, m))?;
        let recorded: Vec<usize> = self.types.iter().map(|(k, _)| *k).collect();
        if starts == recorded {
            return Ok(());
        }
        for k in &recorded {
            if !starts.contains(k) {
                return Err(Reject::at(
                    Rule::Points,
                    *k,
                    "a type is recorded here, but no instruction starts here (the middle of a 32-bit instruction?)",
                ));
            }
        }
        for k in &starts {
            if !recorded.contains(k) {
                return Err(Reject::at(
                    Rule::Points,
                    *k,
                    "an instruction starts here and no type is recorded",
                ));
            }
        }
        Err(Reject::plain(
            Rule::Points,
            "the recorded points are not in increasing order",
        ))
    }

    /// The initial type, from the signature (`initTy`): the `in` registers other than the kept
    /// ones, and each kept register its entry value's variable (its `in` clause, if any, is a fact,
    /// [`Fn::kept_in_facts`]).
    pub fn init_ty(&self) -> Ty {
        let mut regs: Vec<(u8, Lin)> = self
            .sig
            .ins
            .iter()
            .filter(|(r, _)| !self.reg_var.iter().any(|(q, _)| *q == r.0))
            .map(|(r, e)| (r.0, e.clone()))
            .collect();
        regs.extend(self.reg_var.iter().map(|(r, x)| (*r, Lin::var(*x))));
        Ty {
            regs,
            facts: vec![],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        }
    }

    /// The whole function (`check`): `struct_ok`, `fields_ok`, `points_ok`, the entry edge, every
    /// instruction. Short-circuits as the Lean `&&` does between the four first, and then reports
    /// every instruction that fails (the first of them is what `first` names).
    pub fn check(&self, code: &Code) -> Outcome {
        self.check_in(code.into())
    }

    pub(super) fn check_in(&self, code: FunctionCode<'_>) -> Outcome {
        if let Err((rule, m)) = self.struct_ok() {
            return Outcome {
                first: Some(First::StructOk),
                rejects: vec![Reject::plain(rule, m)],
            };
        }
        if let Err(m) = self.fields_ok() {
            return Outcome {
                first: Some(First::FieldsOk),
                rejects: vec![Reject::plain(Rule::Sig, m)],
            };
        }
        if let Err(r) = self.points_ok_in(code) {
            return Outcome {
                first: Some(First::PointsOk),
                rejects: vec![r],
            };
        }
        if let Err(r) = self.edge(None, &self.init_ty(), self.start) {
            return Outcome {
                first: Some(First::EntryEdge),
                rejects: vec![Reject {
                    msg: format!("at the entry: {}", r.msg),
                    ..r
                }],
            };
        }
        let mut out = Outcome::default();
        for &(k, _) in &self.types {
            if let Err(r) = self.instr_in(code, k) {
                if out.first.is_none() {
                    out.first = Some(First::Instr(k));
                }
                out.rejects.push(r);
            }
        }
        if out.first.is_none()
            && let Err(r) = self.returns_ok(code)
        {
            out.first = Some(First::NoReturn);
            out.rejects.push(r);
        }
        if out.first.is_none()
            && let Err(r) = self.exits_ok(code)
        {
            out.first = Some(First::NoExit);
            out.rejects.push(r);
        }
        out
    }

    /// U57 puts the single loop head at the first member of the region.
    pub fn loop_owner(&self) -> &str {
        if self.start != 0
            && let Some((_, name)) = self
                .call_names
                .symbols
                .iter()
                .find(|(a, _)| *a == self.pc_of(0))
        {
            return name;
        }
        &self.name
    }

    /// The loops whose head has no `decreases` (unit U23b): `(offset, address)` of each head.
    pub fn spins(&self) -> Vec<(u32, u32)> {
        self.loops
            .iter()
            .filter(|l| l.spin)
            .map(|l| (2 * l.head as u32, self.pc_of(l.head)))
            .collect()
    }

    /// (Unit U23b, design question 5 (v1)) A `partial` function is accepted only if from every live
    /// point of the record some exit is reachable along the record's live edges: a `ret`, a tail
    /// call or a stop. A waiting loop has an exit branch and passes; a loop that cannot leave
    /// (`j .` after a branch) does not, unless the signature says `ensures false`. `MeetsP` holds of
    /// a function that never returns whatever its exit says; this keeps the result from being
    /// vacuous on a path the record shows. It is a heuristic, outside the theorem: a path may exist
    /// that no run takes.
    fn exits_ok(&self, code: FunctionCode<'_>) -> Result<(), Reject> {
        if !self.sig.partial || self.sig.no_return() {
            return Ok(());
        }
        let live = |s: &Ty| !s.is_bottom() && !self.dead(s);
        // the live points, each with its successors along live edges and whether it exits
        let mut succ: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut exits: BTreeSet<usize> = BTreeSet::new();
        for (k, s) in &self.types {
            if !live(s) {
                continue;
            }
            let Some(d) = code.fetch(*k) else { continue };
            let e = effect(&d.instr);
            let frame_target = code.frame_target(self.size, *k, &d);
            if matches!(e, Effect::Ret)
                || self.stop_at(*k, s, &d.instr).is_some()
                || (frame_target.is_none()
                    && self.tail_shaped(*k, &d.instr)
                    && self.indirect_points(s, &d.instr).is_none())
            {
                exits.insert(*k);
                continue;
            }
            let next = k + usize::from(d.len) / 2;
            let to: Vec<usize> = if matches!(e, Effect::Call) {
                vec![next]
            } else {
                self.succs_with_frame(*k, s, &d, false, frame_target)
                    .map(|v| {
                        v.into_iter()
                            .filter(|(_, t)| live(t))
                            .map(|(kp, _)| kp)
                            .collect()
                    })
                    .unwrap_or_default()
            };
            succ.insert(*k, to);
        }
        // the points from which an exit is reachable, by going backward from the exits
        let mut reach = exits.clone();
        loop {
            let before = reach.len();
            for (k, to) in &succ {
                if !reach.contains(k) && to.iter().any(|kp| reach.contains(kp)) {
                    reach.insert(*k);
                }
            }
            if reach.len() == before {
                break;
            }
        }
        let stuck = succ.keys().find(|k| !reach.contains(k));
        match stuck {
            None => Ok(()),
            Some(k) => Err(Reject::at(
                Rule::Ret,
                *k,
                "no return, tail call or stop is reachable from this point along the record's live edges: a `partial` function that may never return must say so with `ensures false` (its theorem would say nothing of a return)",
            )),
        }
    }

    /// (Unit U20b, design question 7 (a)) A function with stops whose record has no live return
    /// (`ret`, or a tail call) is accepted only with `ensures false`: the theorem then says it never
    /// returns. Rust alone checks this; `Fn.check` accepts such a record.
    fn returns_ok(&self, code: FunctionCode<'_>) -> Result<(), Reject> {
        if self.stops.is_empty() || self.sig.no_return() {
            return Ok(());
        }
        let returns = self.types.iter().any(|(k, s)| {
            !s.is_bottom()
                && code.fetch(*k).is_some_and(|d| {
                    (matches!(effect(&d.instr), Effect::Ret)
                        || (code.frame_target(self.size, *k, &d).is_none()
                            && self.tail_shaped(*k, &d.instr)
                            && self.indirect_points(s, &d.instr).is_none()
                            && self.stop_at(*k, s, &d.instr).is_none()))
                        && !self.dead(s)
                })
        });
        if returns {
            return Ok(());
        }
        Err(Reject::plain(
            Rule::Ret,
            format!(
                "every path of this function that the facts allow ends at a stop ({}): it never returns, and its signature must say so with `ensures false` (the theorem then says that it never returns)",
                self.stops
                    .iter()
                    .map(|(a, n)| format!("`{n}` ({a:#010x})"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folds_rv32_literal_words() {
        let ty = Ty {
            regs: vec![
                (10, Lin::konst(-1)),
                (11, Lin::konst(-2)),
                (12, Lin::konst(3)),
                (13, Lin::konst(0x8000_0000)),
                (14, Lin::konst(0x1_ffff_fffe)),
            ],
            facts: vec![],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        };
        for (form, expected) in [
            (Form::Srli(10, 31), 1),
            (Form::Slli(12, 31), 0x8000_0000),
            (Form::Sltiu(11, -1), 1),
            (Form::Sltiu(10, -1), 0),
            (Form::Slti(14, -1), 1),
            (Form::Slti(10, -1), 0),
            (Form::Slt(13, 0), 1),
            (Form::Sltu(13, 0), 0),
            (Form::Srai(13, 31), 0xffff_ffff),
            (Form::Ori(12, -16), 0xffff_fff3),
            (Form::Div(13, 10), 0x8000_0000),
            (Form::Rem(13, 10), 0),
            (Form::Div(12, 11), 0xffff_ffff),
            (Form::Rem(12, 11), 1),
            (Form::Div(10, 12), 0),
            (Form::Rem(10, 12), 0xffff_ffff),
            (Form::Div(12, 0), 0xffff_ffff),
            (Form::Rem(12, 0), 3),
            (Form::Divu(10, 12), 0x5555_5555),
            (Form::Remu(10, 12), 0),
            (Form::Divu(12, 0), 0xffff_ffff),
            (Form::Remu(12, 0), 3),
            (Form::Mulhu(10, 10), 0xffff_fffe),
            (Form::Andi(10, -16), 0xffff_fff0),
            (Form::And(11, 12), 2),
            (Form::Or(11, 12), 0xffff_ffff),
        ] {
            assert_eq!(
                form_tyx(&ty, form, Var(30)),
                Some((Lin::konst(expected), vec![]))
            );
        }
    }

    #[test]
    fn literal_folding_preserves_nonconstant_facts() {
        let x = Var(30);
        let ty = Ty {
            regs: vec![(10, Lin::konst(255)), (11, Lin::var(Var(1)))],
            facts: vec![],
            fields_dropped: false,
            saved_word: None,
            slots: vec![],
        };
        let v = Lin::var(x);
        let bool_facts = vec![
            Formula::Ge(v.clone()),
            Formula::le(&v, &Lin::konst(1)).unwrap(),
        ];
        for form in [Form::Slt(10, 11), Form::Slti(11, -1)] {
            assert_eq!(
                form_tyx(&ty, form, x),
                Some((v.clone(), bool_facts.clone()))
            );
        }
        let (expr, facts) = form_tyx(&ty, Form::Sltu(10, 11), x).unwrap();
        assert_eq!(expr, v);
        assert_eq!(facts.len(), 3);
        assert_eq!(facts[1..], bool_facts);
        for form in [Form::Mulhu(10, 11), Form::Srai(11, 4), Form::Ori(11, -16)] {
            assert_eq!(form_tyx(&ty, form, x), any_ty(x));
        }
    }

    #[test]
    fn the_blocks_tile_the_window_and_name_each_word() {
        assert_eq!(IO_BLOCKS[0].1, IO_LO);
        assert!(IO_BLOCKS.windows(2).all(|w| w[0].1 < w[1].1));
        assert_eq!(io_block_at(0x600B_484C), Some("EFUSE0"));
        assert_eq!(io_block_at(0x600A_F018), Some("MODEM_LPCON_CLK_CONF"));
        assert_eq!(
            io_block_at(0x600A_9C10),
            Some("MODEM_SYSCON_CLK_CONF_FORCE_ON")
        );
        assert_eq!(io_block_at(0x600C_8004), Some("CACHE"));
        assert_eq!(
            io_block_at(0x600C_FFFC),
            Some("CACHE_L1_CACHE_ACS_FAIL_INT_RAW")
        );
        assert_eq!(io_block_at(IO_HI), None);
        assert_eq!(io_block_at(IO_LO - 4), None);
        // one name per block, so the report of a function's blocks has no name twice
        let names: BTreeSet<_> = IO_BLOCKS.iter().map(|b| b.0).collect();
        assert_eq!(names.len(), IO_BLOCKS.len());
        // the denied blocks and their sizes (base to the next base), as U14a, U18c and U21a fixed
        // them
        let deny: Vec<_> = io_deny().map(|(n, _, size)| (n, size)).collect();
        assert_eq!(deny.len(), 29);
        assert!(deny.contains(&("CPU_APM", 0xFC00)) && deny.contains(&("CACHE", 0x16C)));
        assert!(deny.contains(&("PAU", 0x2000)) && deny.contains(&("PSARM_MEM_MONITOR", 0x1000)));
        assert!(deny.contains(&("MSPI0", 0x344)) && deny.contains(&("INTPRI", 0x90)));
        // the bytes a store may write in `[lo, hi)`
        let open = |lo: i128, hi: i128| -> i128 {
            io_blocks()
                .zip(IO_BLOCKS)
                .filter(|((_, b, _), d)| (lo..hi).contains(b) && !d.2)
                .map(|((_, b, end), _)| end - b)
                .sum()
        };
        // between CPU_APM and PMU a store may write the modem clock registers only: 24 bytes
        assert_eq!(open(0x6009_A000, 0x600B_0000), 0x18);
        // U21a: three words of MSPI0, one of INTPRI, one of CACHE
        assert_eq!(open(0x6000_2000, 0x6000_3000), 0xC);
        assert_eq!(open(0x600C_5000, 0x600C_8000), 0x4);
        assert_eq!(open(0x600C_8000, IO_HI), 0x4);
    }
}
