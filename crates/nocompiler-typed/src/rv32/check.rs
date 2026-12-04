//! The RV32 (ILP32) checker, rule by rule the one of `lean/NoCompiler/RV32/Check.lean`.
//!
//! The data shape is the Lean one (phase4-design.md, "U5 が出力する記録の形"):
//!
//! * [`Ty`]: the type of a point, the registers' value types (a register not listed is any word,
//!   x0 is `0`) and facts. No flags, no capabilities: the borrowed ranges are the signature's and
//!   never change, so they are global facts ([`Fn::glob_facts`]) read by every entailment.
//! * [`Fn`]: the record. Points are parcel indices, `pc_of k = entry + 2k`; `types` has an entry
//!   for the first parcel of each instruction and for no other; `loops` are intervals of points
//!   with a measure.
//! * [`effect`]: the rule table, one [`Effect`] per instruction of the profile; every instruction
//!   it does not name is rejected.
//!
//! [`Fn::check`] is `Fn.check` of the Lean file, conjunct by conjunct and in the same order:
//! `struct_ok` (`structOk`), `points_ok` (`pointsOk`), the entry `edge`, then `instr` at every
//! parcel (`instr`, `ruleAt`, `succs`, `retOk`, `edgeOk`, `sub`, `loadOk`, `storeOk`). A rejection names the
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
use nocompiler_rv::rv32::{BrOp, Decoded, IOp, Instr, LdOp, ROp, ShOp, StOp, decode_at};
use nocompiler_rv::rv32_elf::Code;
use std::cell::Cell;
use std::collections::BTreeMap;

/// 2^32.
pub const TWO32: i128 = 1 << 32;

/// The registers the return check compares with their entry values: `ra`, then sp, gp, tp, s0,
/// s1, s2 to s11 (`keptRegs`).
pub const KEPT: [u8; 16] = [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];

/// The register sp.
pub const SP: u8 = 2;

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
    /// A load outside the borrowed ranges and the stack frame, or not aligned (`loadOk`, `stackOk`).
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
}

impl Reject {
    pub fn at(rule: Rule, k: usize, msg: impl Into<String>) -> Reject {
        Reject {
            rule,
            offset: Some(2 * k as u32),
            line: None,
            msg: msg.into(),
        }
    }
    pub fn plain(rule: Rule, msg: impl Into<String>) -> Reject {
        Reject {
            rule,
            offset: None,
            line: None,
            msg: msg.into(),
        }
    }
}

/// The first conjunct of `Fn.check` that is false: what the Lean agreement test says the Lean
/// checker must refuse at (`structOk`, `pointsOk`, the entry edge, or `instr` at a parcel).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum First {
    StructOk,
    PointsOk,
    EntryEdge,
    Instr(usize),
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
            slots: self.slots.clone(),
        }
    }

    pub fn add_facts(&self, mut ps: Vec<Formula>) -> Ty {
        ps.extend(self.facts.iter().cloned());
        Ty {
            regs: self.regs.clone(),
            facts: ps,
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
}

fn in_loop(l: &Loop, k: usize) -> bool {
    l.head <= k && k <= l.last
}

/// How the value an instruction writes is typed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// `rs1 + sext(imm)`.
    Addi(u8, i32),
    /// `rs1 + rs2`.
    Add(u8, u8),
    /// `rs1 << sh`.
    Slli(u8, u32),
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
    Load(LdOp, u8, u8, i32),
    /// `Store(op, rs1, rs2, off)`: the base is `rs1`; the stored value is not recorded.
    Store(StOp, u8, u8, i32),
    Reject,
}

/// The rule table (`Instr.effect`).
pub fn effect(i: &Instr) -> Effect {
    match *i {
        Instr::IOp(IOp::Addi, rd, rs1, imm) => Effect::Write(rd.0, Form::Addi(rs1.0, imm.signed())),
        Instr::ROp(ROp::Add, rd, rs1, rs2) => Effect::Write(rd.0, Form::Add(rs1.0, rs2.0)),
        Instr::Shift(ShOp::Slli, rd, rs1, sh) => {
            Effect::Write(rd.0, Form::Slli(rs1.0, sh.value & 31))
        }
        Instr::Shift(ShOp::Srli, rd, _, _) => Effect::Write(rd.0, Form::Any),
        Instr::IOp(IOp::Sltiu, rd, _, _) => Effect::Write(rd.0, Form::Any),
        Instr::ROp(ROp::Mul, rd, _, _) => Effect::Write(rd.0, Form::Any),
        Instr::ROp(ROp::Mulh, rd, _, _) => Effect::Write(rd.0, Form::Any),
        Instr::Branch(op, rs1, rs2, off) => Effect::Branch(op, rs1.0, rs2.0, off.signed()),
        Instr::Jal(rd, off) if rd.0 == 0 => Effect::Jump(off.signed()),
        Instr::Jalr(rd, rs1, off) if rd.0 == 0 && rs1.0 == 1 && off.signed() == 0 => Effect::Ret,
        Instr::Load(op, rd, rs1, off) => Effect::Load(op, rd.0, rs1.0, off.signed()),
        Instr::Store(op, rs1, rs2, off) => Effect::Store(op, rs1.0, rs2.0, off.signed()),
        _ => Effect::Reject,
    }
}

/// The instruction at parcel `k` of the function's code (`Code.fetch (pcOf k)`).
pub fn fetch(code: &Code, k: usize) -> Option<Decoded> {
    let lo = *code.halves.get(k)?;
    decode_at(lo, code.halves.get(k + 1).copied())
}

/// The index of the parcel at `pc_of k + off`, if it is one of the function's (`Fn.target`).
pub fn target_of(entry: u32, size: usize, k: usize, off: i32) -> Option<usize> {
    let pc = entry.wrapping_add(2 * k as u32);
    let t = pc.wrapping_add(off as u32);
    let j = (t.wrapping_sub(entry) / 2) as usize;
    (entry.wrapping_add((2 * j) as u32) == t && j < size).then_some(j)
}

/// What a branch tells the two successors (`brFacts`).
fn br_facts(s: &Ty, op: BrOp, rs1: u8, rs2: u8) -> (Vec<Formula>, Vec<Formula>) {
    match (op, s.reg(rs1), s.reg(rs2)) {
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

/// The type of the written value, if it is a linear form of types the point has (`Form.ty`).
fn form_ty(s: &Ty, f: Form) -> Option<Lin> {
    match f {
        Form::Addi(rs1, imm) => s.reg(rs1)?.add_const(i128::from(imm)),
        Form::Add(rs1, rs2) => s.reg(rs1)?.add(&s.reg(rs2)?),
        Form::Slli(rs1, sh) => s.reg(rs1)?.scale(1i128 << sh),
        Form::Any => None,
    }
}

fn reg_name(r: u8) -> &'static str {
    crate::isa::Reg(r).name()
}

/// What `Lean`'s `Fn` has, with the names of the variables for diagnostics.
#[derive(Clone, Debug)]
pub struct Fn {
    pub name: String,
    pub sig: Sig,
    /// The entry address (2-aligned) and the number of 16-bit parcels.
    pub entry: u32,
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
}

type R<T> = Result<T, Reject>;

impl Fn {
    pub fn pc_of(&self, k: usize) -> u32 {
        self.entry.wrapping_add((2 * k) as u32)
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

    /// The facts that hold at every point: the entry constraint and the borrowed capabilities'
    /// ranges (`globFacts`).
    pub fn glob_facts(&self) -> Vec<Formula> {
        let mut v: Vec<Formula> = self.sig.pre.clone();
        for b in &self.sig.borrow {
            if let CapKind::Bytes { base, len, .. } = &b.kind {
                v.push(Formula::Ge(base.clone()));
                v.push(Formula::Ge(len.clone()));
                if let Some(e) = base
                    .add(len)
                    .and_then(|e| Formula::le(&e, &Lin::konst(TWO32)))
                {
                    v.push(e);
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

    /// Check the edge from instruction `k` (or the entry, `k = None`) to `kp`, the type after
    /// the instruction being `s`, under `theta` (`Fn.edgeOk`).
    fn edge_ok(&self, k: Option<usize>, s: &Ty, sp: &Ty, kp: usize, theta: &Subst) -> R<()> {
        let at = |m: String| match k {
            Some(k) => Reject::at(Rule::Edge, k, m),
            None => Reject::plain(Rule::Edge, m),
        };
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
        if back && self.loop_at(kp).is_none() {
            return Err(Reject::at(
                Rule::Rank,
                k.expect("back edge has a source"),
                format!(
                    "backward edge to offset {:#x}, which is not the head of a loop (annotate it with `inv [..] .. decreases ..`)",
                    2 * kp
                ),
            ));
        }
        self.sub(s, theta, sp)
            .map_err(|e| at(format!("edge to offset {:#x}: {}", 2 * kp, e.msg)))?;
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
        self.edge_ok(k, s, sp, kp, &theta)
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

    /// A store of `w` bytes at `e` stays inside a borrowed read-write byte capability and is
    /// aligned to its width (`storeOk`). Err names what failed.
    fn store_ok(&self, s: &Ty, e: &Lin, w: u32) -> Result<(), String> {
        let mut why = String::from("there is no borrowed read-write byte range");
        let mut inside = false;
        for b in &self.sig.borrow {
            let CapKind::Bytes {
                base, len, mode, ..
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

    /// The type after a load from the stack into `rd` (`loadTy`).
    fn load_ty(&self, s: &Ty, op: LdOp, rd: u8, e: &Lin) -> Ty {
        match (op, self.slot_ty(s, e)) {
            (LdOp::Lw, Some(v)) => s.set_reg(rd, v),
            _ => self.write_ty(s, rd, Form::Any),
        }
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
        match form_ty(s, form) {
            Some(e) => s.set_reg(rd, e),
            None => s.set_any(rd, self.fresh_at(s)),
        }
    }

    /// The successors of the instruction `d` at point `k` (type `s`) with the types after it
    /// (`succs`). With `side` false the side condition of a load is not checked: the record
    /// builder uses that to still produce a record that the checker then rejects.
    pub fn succs(&self, k: usize, s: &Ty, d: &Decoded, side: bool) -> R<Vec<(usize, Ty)>> {
        let next = k + usize::from(d.len) / 2;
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
                let Some(j) = target_of(self.entry, self.size, k, off) else {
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
            Effect::Jump(off) => match target_of(self.entry, self.size, k, off) {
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
                let heap = self.load_ok(s, &e, op.width());
                if heap.is_ok() {
                    return Ok(vec![(next, self.write_ty(s, rd, Form::Any))]);
                }
                match self.stack_ok(s, &e, op.width()) {
                    Ok(()) => Ok(vec![(next, self.load_ty(s, op, rd, &e))]),
                    Err(why) => {
                        if side {
                            Err(Reject::at(Rule::Load, k, self.access_msg(heap, why)))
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
                if heap.is_ok() {
                    return Ok(vec![(next, s.clone())]);
                }
                match self.stack_ok(s, &e, op.width()) {
                    Ok(()) => {
                        let mut t = s.clone();
                        t.slots = self.slots_after(s, &e, op.width(), s.reg(rs2));
                        Ok(vec![(next, t)])
                    }
                    Err(why) => {
                        if side {
                            Err(Reject::at(Rule::Store, k, self.access_msg(heap, why)))
                        } else {
                            Ok(vec![(next, s.clone())])
                        }
                    }
                }
            }
            Effect::Ret => Err(Reject::at(Rule::Profile, k, "a return has no successor")),
            Effect::Reject => Err(Reject::at(
                Rule::Profile,
                k,
                format!(
                    "`{}` is outside the profile (addi, add, slli, srli, sltiu, mul, mulh, loads, stores, branches, jal x0, ret)",
                    d.instr.asm(self.pc_of(k))
                ),
            )),
        }
    }

    /// The return check (`retOk`): the kept registers hold their entry values, and the `out`
    /// registers and the exit constraint hold under an instantiation of the `out` variables.
    fn ret_ok(&self, k: usize, s: &Ty) -> R<()> {
        let bad = |m: String| Reject::at(Rule::Ret, k, m);
        for (r, x) in &self.reg_var {
            match s.reg(*r) {
                None => {
                    return Err(bad(format!(
                        "{} has no type at the return (it must hold its entry value)",
                        reg_name(*r)
                    )));
                }
                Some(e) => {
                    if !self.ent_eq(s, &e, &Lin::var(*x)) {
                        return Err(bad(format!(
                            "{} is {} at the return, not its entry value",
                            reg_name(*r),
                            self.show_lin(&e)
                        )));
                    }
                }
            }
        }
        let post = Formula::and(self.sig.post.clone());
        let out = Ty {
            regs: self
                .sig
                .outs
                .iter()
                .map(|(r, e)| (r.0, e.clone()))
                .collect(),
            facts: vec![post.clone()],
            slots: vec![],
        };
        let theta = Self::instantiate(s, &out, &self.sig.out_vars);
        for (r, e) in &self.sig.outs {
            let want = Self::subst_lin(e, &theta)?;
            match s.reg(r.0) {
                None => {
                    return Err(bad(format!(
                        "the `out` register {} has no type at the return",
                        reg_name(r.0)
                    )));
                }
                Some(v) => {
                    if !self.ent_eq(s, &v, &want) {
                        return Err(bad(format!(
                            "the `out` register {} is {} at the return, the signature says {}",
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
                "the exit constraint {} does not follow at the return",
                self.show_formula(&goal)
            )));
        }
        Ok(())
    }

    /// Check instruction `d` at point `k`, of type `s` (`ruleAt`).
    fn rule_at(&self, k: usize, s: &Ty, d: &Decoded) -> R<()> {
        match effect(&d.instr) {
            Effect::Ret => self.ret_ok(k, s),
            _ => {
                for (kp, sp) in self.succs(k, s, d, true)? {
                    self.edge(Some(k), &sp, kp)?;
                }
                Ok(())
            }
        }
    }

    /// Check the instruction at point `k` of the image (`instr`): a parcel without a recorded
    /// type has nothing to check.
    pub fn instr(&self, code: &Code, k: usize) -> R<()> {
        match self.ty_at(k) {
            None => Ok(()),
            Some(s) => match fetch(code, k) {
                Some(d) => self.rule_at(k, s, &d),
                None => Err(Reject::at(
                    Rule::Points,
                    k,
                    "the parcels here do not decode to an instruction of the profile",
                )),
            },
        }
    }

    // ---- structure ----

    /// A borrow of the profile: an unguarded byte range, read-only or read-write, without
    /// fields, not on the heap, over parameters (`borrowOk`).
    fn borrow_ok(&self, b: &crate::sig::SigCap) -> Result<(), String> {
        let params = &self.sig.params;
        if b.guard != Formula::True {
            return Err("a guarded capability is outside the profile".into());
        }
        if b.out_fields.as_ref().is_some_and(|f| !f.is_empty()) {
            return Err("exit fields of a borrow are outside the profile".into());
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
                if *heap || !fields.is_empty() || !u8s.is_empty() {
                    return Err("heap capabilities and fields are outside the profile".into());
                }
                if !base.vars().chain(len.vars()).all(|v| params.contains(&v)) {
                    return Err("a borrowed range may only mention the parameters".into());
                }
                Ok(())
            }
            CapKind::Token(_) => Err("tokens are outside the profile".into()),
        }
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
        if s.partial {
            return Err("`partial` is outside the profile".into());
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
        if self.entry % 2 != 0 {
            return Err("the entry is not 2-aligned".into());
        }
        if 2 * self.size >= 1usize << 32 {
            return Err("the function does not fit the address space".into());
        }
        Ok(())
    }

    /// The parcel indices at which the instructions start, found by decoding from parcel 0
    /// (`starts`): `None` if a parcel does not decode, an instruction would run past `size`,
    /// or the decoding does not end exactly at `size`.
    pub fn starts(&self, code: &Code) -> Result<Vec<usize>, (usize, String)> {
        let mut out = Vec::new();
        let mut k = 0;
        while k != self.size {
            match fetch(code, k) {
                None => {
                    return Err((
                        k,
                        "the parcels here do not decode to an RV32IMC instruction".into(),
                    ));
                }
                Some(d) => {
                    let n = usize::from(d.len) / 2;
                    if k + n > self.size {
                        return Err((
                            k,
                            "the instruction runs past the end of the function".into(),
                        ));
                    }
                    out.push(k);
                    k += n;
                }
            }
        }
        Ok(out)
    }

    /// The recorded points are exactly the starts of the decoded instructions (`pointsOk`).
    pub fn points_ok(&self, code: &Code) -> R<()> {
        let starts = self
            .starts(code)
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

    /// The initial type, from the signature (`initTy`).
    pub fn init_ty(&self) -> Ty {
        let mut regs: Vec<(u8, Lin)> = self.sig.ins.iter().map(|(r, e)| (r.0, e.clone())).collect();
        regs.extend(self.reg_var.iter().map(|(r, x)| (*r, Lin::var(*x))));
        Ty {
            regs,
            facts: vec![],
            slots: vec![],
        }
    }

    /// The whole function (`check`): `struct_ok`, `points_ok`, the entry edge, every instruction.
    /// Short-circuits as the Lean `&&` does between the three first, and then reports every
    /// instruction that fails (the first of them is what `first` names).
    pub fn check(&self, code: &Code) -> Outcome {
        if let Err((rule, m)) = self.struct_ok() {
            return Outcome {
                first: Some(First::StructOk),
                rejects: vec![Reject::plain(rule, m)],
            };
        }
        if let Err(r) = self.points_ok(code) {
            return Outcome {
                first: Some(First::PointsOk),
                rejects: vec![r],
            };
        }
        if let Err(r) = self.edge(None, &self.init_ty(), 0) {
            return Outcome {
                first: Some(First::EntryEdge),
                rejects: vec![Reject {
                    msg: format!("at the entry: {}", r.msg),
                    ..r
                }],
            };
        }
        let mut out = Outcome::default();
        for k in 0..self.size {
            if let Err(r) = self.instr(code, k) {
                if out.first.is_none() {
                    out.first = Some(First::Instr(k));
                }
                out.rejects.push(r);
            }
        }
        out
    }
}
