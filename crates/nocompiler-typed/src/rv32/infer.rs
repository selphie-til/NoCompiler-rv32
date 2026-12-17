//! From a function's code and its `.ann` to the record `check.rs` decides.
//!
//! The record is a hint and is not trusted (the Lean checker proves a recorded function sound,
//! and Rust decides the same record: `Fn::check`). This module only makes it, by running the
//! rules of `check.rs` forward from the entry:
//!
//! * a point reached by exactly one edge, and carrying no annotation, has the type that edge
//!   gives (the type after the instruction before it, plus the facts of a branch);
//! * a point with an annotation (`inv` for a loop head, `join` for a forward join) has the
//!   annotation's type: the registers it lists (`a5: int(i)`; `a4: int` is a fresh variable),
//!   the registers every forward edge agrees on that the loop does not write, and its `where`
//!   facts. A listed register overrides the inherited one; a register that is neither is any
//!   word. The kept registers (ra, sp, gp, tp, s0 to s11) cannot be annotated;
//! * any other point (no edge, or several, and no annotation) is an error: the record cannot be
//!   made, and the message says where to add a `join` or `inv`;
//! * a branch edge whose type is dead (`Fn::dead`, unit U11: the facts contradict each other, as
//!   the fall-through of `bnez a0` does under `where 0 < p`) carries the type [`Ty::bottom`]; an
//!   edge with it does not count at a join, and a point that only such edges reach is dead too
//!   and has `bottom`, whatever its instruction (a call to `__assert_func`) and its annotation;
//! * (unit U20b) a call or jump to a stop of the table (`abort`, `__assert_func` of the image) at a
//!   live point ends the path: it goes into the record's `stops`, and the instruction after a call
//!   gets [`Ty::bottom`] from it, as from a dead edge.
//!
//! A loop is a head with an `inv` and a backward edge to it; its `last` is the source of its last
//! backward edge, its `vars` the bracketed variables, its measure the `decreases` expression
//! (unit U23b: in a `partial` function an `inv` may have none, and the measure is the placeholder 0).
//! Whether the loop is correct is `Fn::check`'s business, not this module's: a record that the
//! rules then refuse (a load outside its range, a measure that does not decrease) is still made,
//! so that the checker can say why.

use super::ann::{Ann, AnnText};
use super::check::{
    CallNames, Callee, Effect, Fn, FunctionCode, KEPT, Loop, Reject, Rule, Ty, effect, target_of,
};
use super::targets::Targets;
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, Var};
use crate::sig::{self, CapKind, Scope};
use crate::syntax::{Annot, SInv, SRegTy, parse_annot_for};
use crate::target::Target;
use nocompiler_rv::rv32::Decoded;
use nocompiler_rv::rv32_elf::Code;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Rejects = Vec<Reject>;

fn ann_err(line: usize, msg: impl Into<String>) -> Reject {
    Reject {
        line: Some(line),
        ..Reject::plain(Rule::Annotation, msg)
    }
}

fn ann_err_at(line: usize, k: usize, msg: impl Into<String>) -> Reject {
    Reject {
        line: Some(line),
        ..Reject::at(Rule::Annotation, k, msg)
    }
}

/// One annotation of a point, resolved: the bracketed variables, the listed registers, the
/// `where` facts and the measure.
struct Resolved {
    line: usize,
    is_loop: bool,
    /// (name, variable) of the bracketed variables.
    brackets: Vec<(String, Var)>,
    regs: Vec<(u8, Lin)>,
    facts: Vec<Formula>,
    decreases: Option<Lin>,
}

/// The signature in the header of the `.ann` of the function `name`, resolved, with the names it
/// numbered (the variables of the rest of the record come after them).
fn header_sig(name: &str, ann: &Ann) -> Result<(sig::Sig, Names), Rejects> {
    let [header] = ann.header.as_slice() else {
        return Err(vec![ann_err(
            1,
            if ann.header.is_empty() {
                "no signature: the header needs `#: fn NAME [params] in .. out ..`"
            } else {
                "the header has more than one annotation; it is the signature, one `fn`"
            },
        )]);
    };
    let parsed = parse_annot_for(&header.text, Target::Riscv32)
        .map_err(|m| vec![ann_err(header.line, m)])?;
    let Annot::Sig(ssig) = parsed else {
        return Err(vec![ann_err(
            header.line,
            "the header annotation must be `fn ...`",
        )]);
    };
    if ssig.name != name {
        return Err(vec![ann_err(
            header.line,
            format!(
                "the signature is for `{}`, the function is `{name}`",
                ssig.name
            ),
        )]);
    }
    if ssig.ins.iter().chain(&ssig.outs).any(|r| r.range.is_some()) {
        return Err(vec![ann_err(
            header.line,
            "`u64(..)` and `i64(..)` are 64-bit ranges; for riscv32 write `int(e)` with a `where` clause",
        )]);
    }
    let mut names = Names::default();
    let sig = sig::resolve_for(
        &ssig,
        header.line,
        &mut names,
        &Scope::new(),
        Target::Riscv32,
    )
    .map_err(|m| vec![ann_err(header.line, m)])?;
    fixed_borrows(&sig).map_err(|m| vec![ann_err(header.line, m)])?;
    Ok((sig, names))
}

/// Refuse a borrow at a fixed address that is not a constant range (unit U15a, question 5 (a) of
/// docs/rv32/u15-globals-design.md). The region of a borrow whose base and length are numbers
/// (`Cap.constRange`, what `global SYM ro|rw` expands to) is shared: the theorem lets other agents
/// write it at any moment. A borrow whose base the entry constraint fixes to one value
/// (`borrow t ↦ bytes[6] ro where t = 1107369612`), or a numeric base with a length that is not a
/// number, would name the same memory as an exclusive range, which no other agent writes. That is
/// U7's meaning, under its assumption, but not what a global is; write `global SYM ro|rw` or the
/// numbers instead.
///
/// The base is fixed when the constraint, taken twice over two copies of the variables, gives that
/// the two bases are equal. A constraint with no solution fixes nothing here (`safe prove` refuses
/// it for want of a witness).
fn fixed_borrows(sig: &sig::Sig) -> Result<(), String> {
    use crate::presburger::{Verdict, prove};
    use crate::sig::CapKind;
    let pre = &sig.pre;
    if prove(pre, &Formula::False) == Verdict::Proved {
        return Ok(());
    }
    let mut vars: BTreeSet<Var> = BTreeSet::new();
    for p in pre {
        p.vars(&mut vars);
    }
    for c in &sig.borrow {
        if let CapKind::Bytes { base, len, .. } = &c.kind {
            vars.extend(base.vars().chain(len.vars()));
        }
    }
    let top = vars.iter().map(|v| v.0).max().unwrap_or(0) + 1;
    let copy: BTreeMap<Var, Lin> = vars
        .iter()
        .map(|v| (*v, Lin::var(Var(v.0 + top))))
        .collect();
    let mut hyps = pre.clone();
    for p in pre {
        match p.map_lin(&mut |l| l.subst_all(&copy)) {
            Some(q) => hyps.push(q),
            None => return Ok(()),
        }
    }
    for c in &sig.borrow {
        let CapKind::Bytes { base, len, .. } = &c.kind else {
            continue;
        };
        if base.is_const() && len.is_const() {
            continue;
        }
        let fixed = base.is_const()
            || match base.subst_all(&copy).and_then(|b2| base.sub(&b2)) {
                Some(d) => prove(&hyps, &Formula::Eq(d)) == Verdict::Proved,
                None => false,
            };
        if fixed {
            return Err(if base.is_const() {
                "a borrow at a fixed address needs a constant length: it is a global, whose bytes other agents may write; write `global SYM ro|rw` or `borrow ADDR ↦ bytes[N] ro|rw` with numbers".into()
            } else {
                "the entry constraint fixes this borrow's base to one address: name a global with `global SYM ro|rw` (or `borrow ADDR ↦ bytes[N] ro|rw` with numbers), whose bytes other agents may write, not with a parameter pinned to its address".into()
            });
        }
    }
    Ok(())
}

/// The signature of the function `name` from its `.ann` header alone. An assumed callee (U9c)
/// has no body that is checked, so only this is read of its `.ann`.
pub fn signature(name: &str, ann: &Ann) -> Result<sig::Sig, Rejects> {
    header_sig(name, ann).map(|(sig, _)| sig)
}

/// Build the record of the function `name` (code `code`) from its `.ann`, for a function that
/// calls nothing (a call is then refused: no function is in its table).
pub fn build(code: &Code, name: &str, ann: &Ann) -> Result<Fn, Rejects> {
    build_in(code, name, ann, vec![], CallNames::default())
}

/// Build the record of the function `name` (code `code`) from its `.ann`, with the table of the
/// functions it may call (`callees`) and what the image says of other addresses (`call_names`,
/// for the message of a refused call). No address is a stop.
pub fn build_in(
    code: &Code,
    name: &str,
    ann: &Ann,
    callees: Vec<Callee>,
    call_names: CallNames,
) -> Result<Fn, Rejects> {
    build_as(code, name, name, ann, callees, call_names, &[])
}

/// [`build_in`] for a function whose `.ann` is another function's (unit U17a): a ROM jump-table
/// entry `name` has the signature of its implementation `sig_name`, the function the header names.
/// (Unit U20b) `stop_table` holds the stops (address and name): a call or jump to one at a live
/// point ends the path, and the record lists it in `stops`.
///
/// The tails (unit U16) are found first as before, with control going on after every call: a
/// function whose record then has no stop gets the record it got before U20b, byte for byte (a call
/// to a stop on a dead path changes nothing). Otherwise the tails are found again with no edge
/// after a call to a stop, so that a backward jump into the block that ends at the stop is a tail
/// (`xTaskGetIdleTaskHandleForCore`), and that record is the result if it is made.
pub fn build_as(
    code: &Code,
    name: &str,
    sig_name: &str,
    ann: &Ann,
    callees: Vec<Callee>,
    call_names: CallNames,
    stop_table: &[(u32, String)],
) -> Result<Fn, Rejects> {
    if let Some((&offset, target)) = ann.targets.first_key_value() {
        return Err(vec![ann_err_at(
            target.line,
            (offset / 2) as usize,
            "`target` requires ELF closed-set checking",
        )]);
    }
    build_with_targets(
        code.into(),
        name,
        sig_name,
        ann,
        callees,
        call_names,
        stop_table,
        &Targets::new(),
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_with_targets(
    code: FunctionCode<'_>,
    name: &str,
    sig_name: &str,
    ann: &Ann,
    callees: Vec<Callee>,
    call_names: CallNames,
    stop_table: &[(u32, String)],
    targets: &Targets,
) -> Result<Fn, Rejects> {
    let plain = build_tails(
        code,
        name,
        sig_name,
        ann,
        callees.clone(),
        call_names.clone(),
        stop_table,
        targets,
        false,
    );
    let inferred = if stop_table.is_empty() || plain.as_ref().is_ok_and(|f| f.stops.is_empty()) {
        plain
    } else {
        let ended = build_tails(
            code, name, sig_name, ann, callees, call_names, stop_table, targets, true,
        );
        if ended.is_ok() || plain.is_err() {
            ended
        } else {
            plain
        }
    };
    inferred.map(|mut f| {
        prune_dead_facts(&mut f, code);
        with_callee_stops(f)
    })
}

/// The sole variable of bounds satisfied at zero. Even a dead variable's divisibility
/// fact can supply a witness for a different variable in STy.factCands.
fn zero_witness(fact: &Formula) -> Option<Var> {
    let expr = match fact {
        Formula::Ge(e) if e.konst >= 0 => e,
        Formula::And(fs) => {
            let (first, rest) = fs.split_first()?;
            let v = zero_witness(first)?;
            return rest.iter().all(|f| zero_witness(f) == Some(v)).then_some(v);
        }
        _ => return None,
    };
    if expr.terms.len() == 1 {
        expr.vars().next()
    } else {
        None
    }
}

fn point_live_vars(ty: &Ty) -> BTreeSet<Var> {
    let mut live = ty
        .regs
        .iter()
        .flat_map(|(_, e)| e.vars())
        .chain(ty.slots.iter().flat_map(|(_, e)| e.vars()))
        .collect();
    for fact in &ty.facts {
        if zero_witness(fact).is_none() {
            fact.vars(&mut live);
        }
    }
    live
}

fn prune_dead_facts(f: &mut Fn, code: FunctionCode<'_>) {
    let sig = &f.sig;
    let mut protected: BTreeSet<_> = f.protected_vars().into_iter().collect();
    protected.extend(sig.out_vars.iter().copied());
    protected.extend(sig.ins.iter().chain(&sig.outs).flat_map(|(_, e)| e.vars()));
    for fact in sig.pre.iter().chain(&sig.post) {
        fact.vars(&mut protected);
    }
    for cap in sig.borrow.iter().chain(&sig.take).chain(&sig.give) {
        cap.guard.vars(&mut protected);
        if let CapKind::Bytes {
            base,
            len,
            fields,
            u8s,
            ..
        } = &cap.kind
        {
            protected.extend(base.vars().chain(len.vars()));
            protected.extend(fields.values().chain(u8s.values()).flat_map(Lin::vars));
        }
        protected.extend(
            cap.out_fields
                .iter()
                .flat_map(|fs| fs.values())
                .flat_map(Lin::vars),
        );
    }
    for l in &f.loops {
        protected.extend(l.vars.iter().copied().chain(l.meas.vars()));
    }

    let mut pending = Vec::new();
    let mut removable: Vec<BTreeSet<_>> = f
        .types
        .iter()
        .enumerate()
        .map(|(i, (_, ty))| {
            let mut live = point_live_vars(ty);
            let mut dead = BTreeSet::new();
            for v in ty.facts.iter().filter_map(zero_witness) {
                if protected.contains(&v) {
                    live.insert(v);
                } else if !live.contains(&v) {
                    dead.insert(v);
                }
            }
            pending.extend(live.into_iter().map(|v| (i, v)));
            dead
        })
        .collect();
    if removable.iter().all(BTreeSet::is_empty) {
        return;
    }

    let mut predecessors = vec![Vec::new(); f.types.len()];
    for (i, (k, ty)) in f.types.iter().enumerate() {
        let Some(d) = code.fetch(*k) else { continue };
        let effect = effect(&d.instr);
        let next = k + usize::from(d.len) / 2;
        let target = |off| target_of(f.entry, f.size, *k, off);
        let successors = match effect {
            Effect::Branch(_, _, _, off) => [Some(next), target(off)],
            Effect::Jump(off) => [target(off), None],
            _ if code.frame_target(f.size, *k, &d).is_some() => {
                [code.frame_target(f.size, *k, &d), None]
            }
            Effect::Ret | Effect::Reject => [None, None],
            _ => [Some(next), None],
        };
        // Edge instantiation may lack a register to recover a fresh ID, or misidentify
        // overlapping IDs when a call produces several results. Preserve freshAt when a
        // successor needs one of these results.
        let fresh_base = matches!(
            effect,
            Effect::Call | Effect::Write(0, _) | Effect::Load(_, 0, _, _)
        )
        .then(|| Var(ty.max_var()))
        .filter(|max| max.0 >= f.fresh && removable[i].contains(max));
        for kp in successors
            .into_iter()
            .flatten()
            .chain(f.indirect_points(ty, &d.instr).into_iter().flatten())
        {
            if let Ok(j) = f.types.binary_search_by_key(&kp, |(k, _)| *k) {
                predecessors[j].push((i, fresh_base));
            }
        }
    }

    while let Some((j, needed)) = pending.pop() {
        for &(i, fresh_base) in &predecessors[j] {
            let needed = fresh_base.filter(|max| needed > *max).unwrap_or(needed);
            if removable[i].remove(&needed) {
                pending.push((i, needed));
            }
        }
    }
    for ((_, ty), dead) in f.types.iter_mut().zip(removable) {
        // Every dropped variable is absent from the retained facts and can be set to zero.
        ty.facts
            .retain(|fact| zero_witness(fact).is_none_or(|v| !dead.contains(&v)));
    }
}

/// (Unit U20c) The record with its callees' stops added to its own (`Prog.okAS` asks a callee's
/// stops to be among its caller's): a call or tail call to a callee that may stop may end at one of
/// them. Every callee of the table counts, called on a live path or not. A record whose callees
/// have no stops is unchanged.
fn with_callee_stops(mut f: Fn) -> Fn {
    if f.callees.iter().all(|c| c.stops.is_empty()) {
        return f;
    }
    let mut all: BTreeMap<u32, String> = f.stops.drain(..).collect();
    for c in &f.callees {
        all.extend(c.stops.iter().cloned());
    }
    f.stops = all.into_iter().collect();
    f
}

/// [`build_as`] with the tails found with (`stop_tails`) or without an end at each call to a stop.
#[allow(clippy::too_many_arguments)]
fn build_tails(
    code: FunctionCode<'_>,
    name: &str,
    sig_name: &str,
    ann: &Ann,
    callees: Vec<Callee>,
    call_names: CallNames,
    stop_table: &[(u32, String)],
    targets: &Targets,
    stop_tails: bool,
) -> Result<Fn, Rejects> {
    let size = if code.linked_fill() && ann.blocks.iter().any(|b| b.offset == 0x8a) {
        super::check::FILL_LIMIT
    } else {
        code.size()
    };
    let entry = code.body.base;
    let mut errs: Rejects = Vec::new();

    // ---- the signature ----
    let (sig, mut names) = header_sig(sig_name, ann)?;
    let sig_scope: Scope = sig
        .params
        .iter()
        .map(|v| (sig.src_names[v].clone(), *v))
        .collect();

    // the kept registers' entry variables, after everything the signature named
    let reg_var: Vec<(u8, Var)> = KEPT
        .iter()
        .map(|r| (*r, names.fresh(&format!("{}0", Reg(*r).name()))))
        .collect();

    // ---- the instructions, and their edges ----
    let insns = code
        .instructions(size)
        .map_err(|(k, msg)| vec![Reject::at(Rule::Points, k, msg)])?;
    let starts: BTreeSet<usize> = insns.iter().map(|(k, _)| *k).collect();
    // Padding breaks physical fallthrough. A block after a gap can be
    // visited before its only predecessor. Propose bottom if no edge has
    // reached it yet; the checker must validate every later incoming edge.
    let after_padding: BTreeSet<_> = insns
        .windows(2)
        .filter(|w| code.frame.is_none() && w[0].0 + usize::from(w[0].1.len) / 2 < w[1].0)
        .map(|w| w[1].0)
        .collect();
    // (U20b) the calls that go to a stop, as the instructions read (the types decide each below):
    // control does not go on after them
    let stop_calls: BTreeSet<usize> = super::call_sites(code.body)
        .into_iter()
        .filter(|(_, t)| stop_tails && stop_table.iter().any(|(a, _)| a == t))
        .map(|(k, _)| k)
        .collect();
    // backward edges: head -> the last source
    let mut last_of: BTreeMap<usize, usize> = BTreeMap::new();
    let succ_targets = |k: usize, d: &Decoded| -> Vec<usize> {
        match effect(&d.instr) {
            Effect::Branch(_, _, _, off) => target_of(entry, size, k, off).into_iter().collect(),
            Effect::Jump(off) => target_of(entry, size, k, off).into_iter().collect(),
            _ => code.frame_target(size, k, d).into_iter().collect(),
        }
    };
    // every successor of an instruction (the next one included, where control continues)
    let succ_all = |k: usize, d: &Decoded| -> Vec<usize> {
        let next = k + usize::from(d.len) / 2;
        let mut v = succ_targets(k, d);
        if !stop_calls.contains(&k)
            && code.frame_target(size, k, d).is_none()
            && matches!(
                effect(&d.instr),
                Effect::Write(..)
                    | Effect::Load(..)
                    | Effect::Store(..)
                    | Effect::Branch(..)
                    | Effect::Call
                    | Effect::Auipc(..)
            )
        {
            v.push(next);
        }
        v
    };
    for (k, d) in &insns {
        for j in succ_targets(*k, d) {
            if j <= *k {
                let e = last_of.entry(j).or_insert(*k);
                *e = (*e).max(*k);
            }
        }
    }
    // the registers written by the instructions of the loop with head `h`: the natural loop,
    // the instructions between the head and the last backward edge that reach a backward edge to
    // the head (an exit inside the interval, such as nc_sum's, is not part of it)
    let writes = |h: usize, last: usize| -> BTreeSet<u8> {
        let mut body: BTreeSet<usize> = BTreeSet::new();
        for (k, d) in insns.iter().rev().filter(|(k, _)| *k >= h && *k <= last) {
            let succs = succ_all(*k, d);
            if succs.contains(&h) || succs.iter().any(|j| *j > *k && body.contains(j)) {
                body.insert(*k);
            }
        }
        insns
            .iter()
            .filter(|(k, _)| body.contains(k))
            .flat_map(|(k, d)| match effect(&d.instr) {
                Effect::Write(rd, _) | Effect::Load(_, rd, _, _) | Effect::Auipc(rd, _) => vec![rd],
                // a call leaves only sp, gp, tp and s0 to s11 as they were (`afterCall`)
                Effect::Call => (1u8..32).filter(|r| !KEPT[1..].contains(r)).collect(),
                Effect::Reject if *k == 0 && code.frame_target(size, *k, d).is_some() => vec![5],
                _ => vec![],
            })
            .collect()
    };

    // ---- the annotations of the points ----
    let mut at: BTreeMap<usize, Vec<&AnnText>> = BTreeMap::new();
    for b in &ann.blocks {
        let body_size = code.body.halves.len();
        if b.offset % 2 != 0 || b.offset as usize / 2 >= body_size {
            errs.push(ann_err(
                b.line,
                format!(
                    "{}: offset {:#x} is not an instruction of the function ({} bytes)",
                    b.label,
                    b.offset,
                    2 * body_size
                ),
            ));
            continue;
        }
        let k = b.offset as usize / 2;
        if !starts.contains(&k) {
            errs.push(ann_err(
                b.line,
                format!(
                    "{}: offset {:#x} is the middle of a 32-bit instruction, not the start of one",
                    b.label, b.offset
                ),
            ));
            continue;
        }
        at.insert(k, b.annots.iter().collect());
    }
    // resolved in increasing order, so that an inner loop sees the variables of the outer ones
    let mut resolved: BTreeMap<usize, Resolved> = BTreeMap::new();
    let mut active: Vec<(usize, Vec<(String, Var)>)> = Vec::new(); // (last, bracket variables)
    for (k, annots) in &at {
        active.retain(|(last, _)| *last >= *k);
        if annots.len() > 1 {
            errs.push(ann_err_at(
                annots[1].line,
                *k,
                "two annotations on one point",
            ));
            continue;
        }
        let Some(a) = annots.first() else { continue };
        let parsed = match parse_annot_for(&a.text, Target::Riscv32) {
            Ok(p) => p,
            Err(m) => {
                errs.push(ann_err_at(a.line, *k, m));
                continue;
            }
        };
        let inv = match parsed {
            Annot::Inv(i) => i,
            Annot::Sig(_) => {
                errs.push(ann_err_at(
                    a.line,
                    *k,
                    "a signature can only be in the header",
                ));
                continue;
            }
            Annot::With(_) => {
                errs.push(ann_err_at(
                    a.line,
                    *k,
                    "`with` hints are not used for riscv32 (the instantiation is searched)",
                ));
                continue;
            }
        };
        match resolve_inv(&inv, a.line, *k, &mut names, &sig_scope, &active) {
            Ok(r) => {
                if r.is_loop
                    && let Some(last) = last_of.get(k)
                {
                    active.push((*last, r.brackets.clone()));
                }
                resolved.insert(*k, r);
            }
            Err(e) => errs.push(e),
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }

    // ---- the loops ----
    let mut loops: Vec<Loop> = Vec::new();
    for (k, r) in &resolved {
        let Some(last) = last_of.get(k) else { continue };
        if !r.is_loop {
            continue;
        }
        // (U23b) in a `partial` function a loop head may have no measure: the placeholder 0, which
        // no edge checks (`edgeOk0`)
        let (meas, spin) = match r.decreases.clone() {
            Some(m) => (m, false),
            None if sig.partial => (Lin::konst(0), true),
            None => {
                errs.push(ann_err_at(
                    r.line,
                    *k,
                    "a loop head needs `decreases EXPR` (a measure that every backward edge to it lowers), or the function must be `partial` (`#: partial fn ...`: its theorem then does not say that it returns)",
                ));
                continue;
            }
        };
        loops.push(Loop {
            head: *k,
            last: *last,
            vars: r.brackets.iter().map(|(_, v)| *v).collect(),
            meas,
            spin,
        });
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    loops.sort_by_key(|l| l.head);

    // ---- the tails (U16) ----
    //
    // A backward edge `k -> j` to a point that is no loop head, where `k` cannot be reached from
    // `j`: the points reachable from `j` are a tail. They are closed under `succ_all`, which holds
    // every edge `succs` gives, so no edge of the record leaves them (`tailsClosed`).
    let insn_at: BTreeMap<usize, &Decoded> = insns.iter().map(|(k, d)| (*k, d)).collect();
    // Scan physical addresses only. The linked memset context adds 2^31
    // to type keys without extending the code by another 2^32 bytes.
    let calls = super::scan_calls(code.body, code.size());
    let reach = |j: usize, dead_edges: &BTreeSet<(usize, usize)>| -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![j];
        while let Some(x) = todo.pop() {
            let Some(d) = insn_at.get(&x) else { continue };
            if seen.insert(x) {
                todo.extend(
                    succ_all(x, d)
                        .into_iter()
                        .filter(|y| !dead_edges.contains(&(x, *y))),
                );
                // Include the fall-through chain of a forward jump table in the
                // rank proposal. The checker validates every actual target.
                if matches!(d.instr, nocompiler_rv::rv32::Instr::Jalr(rd,..) if rd.0==0)
                    && matches!(effect(&d.instr), Effect::Reject)
                    && code.frame_target(size, x, d).is_none()
                    && !targets.contains_key(&x)
                    && !matches!(calls.get(&x), Some(Some(_)))
                {
                    todo.push(x + usize::from(d.len) / 2);
                }
            }
        }
        seen
    };
    let propose_tails = |loops: &[Loop], dead_edges: &BTreeSet<(usize, usize)>| {
        let mut tails: Vec<Vec<usize>> = Vec::new();
        for (k, d) in &insns {
            for j in succ_targets(*k, d) {
                if j > *k || loops.iter().any(|l| l.head == j) || dead_edges.contains(&(*k, j)) {
                    continue;
                }
                let c = reach(j, dead_edges);
                let t: Vec<usize> = c.iter().copied().collect();
                if !c.contains(k) && !tails.contains(&t) {
                    tails.push(t);
                }
            }
        }
        tails
    };
    let rank_order = |tails: &[Vec<usize>]| {
        let mut order: Vec<usize> = insns.iter().map(|(k, _)| *k).collect();
        order.sort_by_key(|k| {
            let inside: Vec<bool> = tails.iter().map(|t| t.contains(k)).collect();
            (inside, *k)
        });
        order
    };
    let tails = propose_tails(&loops, &BTreeSet::new());
    let has_unranked_edge = insns.iter().any(|(k, d)| {
        succ_targets(*k, d).into_iter().any(|j| {
            j <= *k
                && !loops.iter().any(|l| l.head == j)
                && !tails.iter().any(|t| t.contains(&j) && !t.contains(k))
        })
    });

    let fresh = names.len() as u32;
    let f0 = Fn {
        name: name.to_string(),
        sig,
        entry,
        start: 0,
        size,
        reg_var,
        loops,
        types: vec![],
        fresh,
        names,
        queries: Cell::new(0),
        callees,
        call_names,
        tails,
        stops: Vec::new(),
    };
    // (U20b) the stop the instruction at a live point `k` of type `ty` goes to, if any: the shape
    // and the conditions of `stopOk`, with the table for `stops`
    let stop_of = |f0: &Fn, k: usize, ty: &Ty, d: &Decoded| -> Option<(u32, String)> {
        let linked = match d.instr {
            nocompiler_rv::rv32::Instr::Jal(rd, _) | nocompiler_rv::rv32::Instr::Jalr(rd, _, _) => {
                rd.0 == 0 || rd.0 == 1
            }
            _ => false,
        };
        if !linked {
            return None;
        }
        let t = f0.call_target(k, ty, &d.instr).ok()?;
        let named = stop_table.iter().find(|(a, _)| *a == t)?;
        (t % 2 == 0 && !super::check::dom_mem(&f0.full_dom(), t) && !f0.dead(ty))
            .then(|| named.clone())
    };

    // ---- the types, forward ----
    //
    // The stack slots follow the edges like the registers. At an annotated point (a loop head or
    // a join) a slot is kept when every forward edge agrees on it; a slot that a backward edge
    // does not bring back unchanged (the loop stores over it, or raises sp past it) is dropped
    // from the head, and the pass runs again.
    let pass = |f0: &Fn,
                dropped: &BTreeMap<usize, BTreeSet<i128>>,
                assumed_dead: &BTreeSet<(usize, usize)>,
                discover: bool| {
        let order = rank_order(&f0.tails);
        let mut pending: VecDeque<_> = order.into();
        let mut visited = BTreeSet::new();
        let mut deferred = 0;
        let mut dead_edges = BTreeSet::new();
        let mut errs: Rejects = Vec::new();
        let mut incoming: BTreeMap<usize, Vec<Ty>> = BTreeMap::new();
        incoming.entry(0).or_default().push(f0.init_ty());
        for &(_, target) in assumed_dead {
            incoming.entry(target).or_default().push(Ty::bottom());
        }
        let mut backs: Vec<(usize, Ty)> = Vec::new();
        let mut types: Vec<(usize, Ty)> = Vec::new();
        let mut stops: BTreeMap<u32, String> = BTreeMap::new();
        let mut failed_edges = BTreeMap::new();
        while let Some(k) = pending.pop_front() {
            let k = &k;
            if discover
                && deferred < pending.len()
                && !incoming
                    .get(k)
                    .is_some_and(|inc| inc.iter().any(|ty| !ty.is_bottom()))
            {
                pending.push_back(*k);
                deferred += 1;
                continue;
            }
            deferred = 0;
            visited.insert(*k);
            let later = |_: usize, kp: usize| !visited.contains(&kp);
            let d = insn_at[k];
            let inc = incoming.remove(k).unwrap_or_default();
            // the edges from dead types (U11) do not weaken the type here; a point that only
            // they reach is dead itself, and so are the points after it
            // The wider fixed ROM save helpers jump over alternate entry prologues.
            // Retain those instruction points and check any incoming edge against bottom.
            let all_dead = (!inc.is_empty() && inc.iter().all(Ty::is_bottom))
                || (inc.is_empty()
                    && !failed_edges.contains_key(k)
                    && (code.in_frame_save(*k)
                        || (after_padding.contains(k) && !resolved.contains_key(k))));
            let inc: Vec<Ty> = inc.into_iter().filter(|t| !t.is_bottom()).collect();
            let target = targets.get(k);
            let dead_target =
                |line| ann_err_at(line, *k, "`target` is unused at an unreachable instruction");
            if let Some(t) = target
                && inc.is_empty()
            {
                errs.push(
                    failed_edges
                        .remove(k)
                        .unwrap_or_else(|| dead_target(t.line)),
                );
                break;
            }
            if all_dead {
                let mut next = succ_targets(*k, d);
                next.push(k + usize::from(d.len) / 2);
                for kp in next.into_iter().filter(|kp| later(*k, *kp)) {
                    incoming.entry(kp).or_default().push(Ty::bottom());
                }
                types.push((*k, Ty::bottom()));
                continue;
            }
            let ty = match resolved.get(k) {
                Some(r) => {
                    let written = match f0.loop_at(*k) {
                        Some(l) => writes(l.head, l.last),
                        None => BTreeSet::new(),
                    };
                    annotated_ty(f0, r, &inc, &written, dropped.get(k))
                }
                None => match inc.as_slice() {
                    [one] => one.clone(),
                    [] => {
                        // A failed instruction can hide the cause behind a missing edge.
                        // Only refine the diagnostic once inference already failed.
                        if let Some(r) = failed_edges.remove(k) {
                            errs.push(r);
                            break;
                        }
                        // Rank order may visit this point before its physical
                        // predecessor. Its register type is then still unknown.
                        let predecessor = insn_at.range(..*k).next_back();
                        if let Some((&prev, d)) = predecessor
                            && let Some(r) = f0.unsupported_link(prev, &d.instr)
                        {
                            errs.push(r);
                            break;
                        }
                        if let Some((&prev, d)) = predecessor
                            && let nocompiler_rv::rv32::Instr::Jalr(rd, rs, _) = d.instr
                            && rd.0 == 0
                            && matches!(effect(&d.instr), Effect::Reject)
                            && !super::call_sites(code.body)
                                .iter()
                                .any(|(site, _)| *site == prev)
                        {
                            errs.push(Reject::at(Rule::Call, prev, format!(
                                "the instruction scan cannot resolve this indirect jump through {}. No incoming edge was found at +{:#x}. An internal jump needs a bounded target and checked edges to all destinations",
                                Reg(rs.0).name(), 2 * k
                            )));
                            break;
                        }
                        errs.push(Reject::at(
                            Rule::Annotation,
                            *k,
                            "no edge from the entry reaches this instruction before it (dead code, or only a backward edge): add a `join` annotation here",
                        ));
                        break;
                    }
                    many => {
                        errs.push(Reject::at(
                            Rule::Annotation,
                            *k,
                            format!(
                                "{} edges arrive here: add a `join` (or, for a loop head, `inv [..] .. decreases ..`) annotation at [at .L{name}_{:x}]",
                                many.len(),
                                2 * k
                            ),
                        ));
                        break;
                    }
                },
            };
            if let Some(t) = target {
                if f0.dead(&ty) {
                    errs.push(dead_target(t.line));
                    break;
                }
                let why = match f0.call_target(*k, &ty, &d.instr) {
                    Ok(addr) if addr == t.addr => None,
                    Ok(addr) => Some(format!("the register type gives {addr:#010x}")),
                    Err(why) => Some(why),
                };
                if let Some(why) = why {
                    errs.push(Reject::at(
                        Rule::Call,
                        *k,
                        format!("`target` designates {:#010x}, but {why}", t.addr),
                    ));
                    break;
                }
            }
            // (U20b) a stop ends the path: the instruction after a call is reached by no edge from it
            if let Some((t, n)) = stop_of(f0, *k, &ty, d) {
                stops.insert(t, n);
                let next = k + usize::from(d.len) / 2;
                if matches!(effect(&d.instr), Effect::Call) && later(*k, next) {
                    incoming.entry(next).or_default().push(Ty::bottom());
                }
                types.push((*k, ty));
                continue;
            }
            // the successors, for the points after this one (the side conditions are checked later)
            let frame_target = code.frame_target(size, *k, d);
            if frame_target.is_some()
                || !matches!(effect(&d.instr), Effect::Ret | Effect::Reject)
                || f0.indirect_points(&ty, &d.instr).is_some()
            {
                match f0.succs_with_frame(*k, &ty, d, false, frame_target) {
                    Ok(outs) => {
                        let branch = matches!(effect(&d.instr), Effect::Branch(..));
                        let mut live_targets = BTreeSet::new();
                        for (kp, sp) in outs {
                            // a branch whose facts contradict the type's: the edge is never
                            // taken (`edgeOk` accepts it, U11)
                            let dead = branch && f0.dead(&sp);
                            if discover && branch {
                                if dead {
                                    dead_edges.insert((*k, kp));
                                } else {
                                    live_targets.insert(kp);
                                }
                            }
                            if later(*k, kp) {
                                incoming.entry(kp).or_default().push(if dead {
                                    Ty::bottom()
                                } else {
                                    sp
                                });
                            } else if !dead {
                                backs.push((kp, sp));
                            }
                        }
                        for kp in live_targets {
                            dead_edges.remove(&(*k, kp));
                        }
                    }
                    // a call that has no type after it (no such callee, a parameter with no
                    // register) cannot be told apart from dead code below: say it here
                    Err(r) if matches!(effect(&d.instr), Effect::Call) => {
                        errs.push(f0.indirect_error(code.body, *k, &ty, &d.instr).unwrap_or(r));
                        break;
                    }
                    Err(r) => {
                        failed_edges.insert(frame_target.unwrap_or(k + usize::from(d.len) / 2), r);
                    }
                }
            }
            types.push((*k, ty));
        }
        types.sort_by_key(|(k, _)| *k);
        (types, backs, errs, stops, dead_edges)
    };
    let infer = |f0: &Fn, assumed_dead: &BTreeSet<(usize, usize)>| {
        let mut dropped: BTreeMap<usize, BTreeSet<i128>> = BTreeMap::new();
        for round in 1..=8 {
            let (types, backs, errs, stops, _) = pass(f0, &dropped, assumed_dead, false);
            if !errs.is_empty() {
                return Err(errs);
            }
            let mut changed = false;
            for (h, after) in &backs {
                let Some((_, head)) = types.iter().find(|(k, _)| k == h) else {
                    continue;
                };
                for (c, e) in &head.slots {
                    if after.slots.iter().find(|(d, _)| d == c).map(|(_, x)| x) != Some(e) {
                        changed |= dropped.entry(*h).or_default().insert(*c);
                    }
                }
            }
            if !changed || round == 8 {
                return Ok((types, stops));
            }
        }
        unreachable!()
    };
    // A branch contradicted by the entry contract can make a syntactic cycle
    // acyclic. Probe by delaying points with no live input, then infer afresh
    // in the proposed rank order. The checker validates every live edge.
    let mut f0 = f0;
    let empty = BTreeSet::new();
    let (types, stops) = match infer(&f0, &empty) {
        Err(original) if has_unranked_edge => {
            let (_, _, _, _, dead_edges) = pass(&f0, &BTreeMap::new(), &empty, true);
            let tails = propose_tails(&f0.loops, &dead_edges);
            if tails == f0.tails {
                return Err(original);
            }
            f0.tails = tails;
            infer(&f0, &dead_edges)?
        }
        result => result?,
    };
    Ok(Fn {
        types,
        stops: stops.into_iter().collect(),
        ..f0
    })
}

/// The annotation's own variables and types, in the scope of the signature and of the loops
/// around the point.
fn resolve_inv(
    inv: &SInv,
    line: usize,
    k: usize,
    names: &mut Names,
    sig_scope: &Scope,
    active: &[(usize, Vec<(String, Var)>)],
) -> Result<Resolved, Reject> {
    if !inv.slots.is_empty() {
        return Err(ann_err_at(line, k, "stack slots are not in the profile"));
    }
    let mut scope = sig_scope.clone();
    for (_, vs) in active {
        for (n, v) in vs {
            scope.insert(n.clone(), *v);
        }
    }
    let mut brackets = Vec::new();
    for n in &inv.vars {
        if scope.contains_key(n) && sig_scope.contains_key(n) {
            return Err(ann_err_at(
                line,
                k,
                format!("`{n}` is already a parameter of the signature"),
            ));
        }
        let v = names.fresh(n);
        scope.insert(n.clone(), v);
        brackets.push((n.clone(), v));
    }
    let mut regs: Vec<(u8, Lin)> = Vec::new();
    for rt in &inv.regs {
        regs.push(reg_type(rt, line, k, names, &scope)?);
    }
    let mut facts = Vec::new();
    for w in &inv.wher {
        let f = sig::formula(w, &scope).map_err(|m| ann_err_at(line, k, m))?;
        facts.extend(f.conjuncts());
    }
    let decreases = match &inv.decreases {
        Some(e) => Some(sig::lin(e, &scope).map_err(|m| ann_err_at(line, k, m))?),
        None => None,
    };
    Ok(Resolved {
        line,
        is_loop: inv.is_loop,
        brackets,
        regs,
        facts,
        decreases,
    })
}

fn reg_type(
    rt: &SRegTy,
    line: usize,
    k: usize,
    names: &mut Names,
    scope: &Scope,
) -> Result<(u8, Lin), Reject> {
    let r = rt.reg.0;
    if r == 0 || KEPT.contains(&r) {
        return Err(ann_err_at(
            line,
            k,
            format!(
                "{} cannot be annotated (x0 is 0; ra, sp, gp, tp and s0 to s11 keep their entry values)",
                rt.reg.name()
            ),
        ));
    }
    if rt.range.is_some() {
        return Err(ann_err_at(
            line,
            k,
            "`u64(..)` and `i64(..)` are 64-bit ranges; write `int(e)` with a `where` clause",
        ));
    }
    let e = match &rt.expr {
        Some(e) => sig::lin(e, scope).map_err(|m| ann_err_at(line, k, m))?,
        None => Lin::var(names.fresh(rt.reg.name())),
    };
    Ok((r, e))
}

/// The type at an annotated point: the listed registers, then the registers every forward edge
/// agrees on (not those a loop writes), and the annotation's facts.
fn annotated_ty(
    f: &Fn,
    r: &Resolved,
    inc: &[Ty],
    written: &BTreeSet<u8>,
    dropped: Option<&BTreeSet<i128>>,
) -> Ty {
    let mut regs: Vec<(u8, Lin)> = r.regs.clone();
    for reg in 1u8..32 {
        if regs.iter().any(|(q, _)| *q == reg) || written.contains(&reg) {
            continue;
        }
        let inherited = match inc.split_first() {
            Some((first, rest)) => first
                .reg(reg)
                .filter(|e| rest.iter().all(|t| t.reg(reg).as_ref() == Some(e))),
            None => f
                .reg_var
                .iter()
                .find(|(q, _)| *q == reg)
                .map(|(_, x)| Lin::var(*x)),
        };
        if let Some(e) = inherited {
            regs.push((reg, e));
        }
    }
    regs.sort_by_key(|(q, _)| *q);
    // the slots every forward edge agrees on, that no backward edge has taken away
    let slots: Vec<(i128, Lin)> = match inc.split_first() {
        Some((first, rest)) => first
            .slots
            .iter()
            .filter(|p| rest.iter().all(|t| t.slots.contains(p)))
            .filter(|(c, _)| !dropped.is_some_and(|d| d.contains(c)))
            .cloned()
            .collect(),
        None => vec![],
    };
    let mut facts = r.facts.clone();
    // The annotation cannot name a saved register. Preserve bounds and
    // congruences on its inherited variable when every forward edge agrees.
    // Loop invariants still need to cover later back edges explicitly.
    if !r.is_loop
        && let [first, _, ..] = inc
    {
        let kept: BTreeSet<_> = regs
            .iter()
            .filter(|(reg, _)| KEPT.contains(reg))
            .filter_map(|(_, e)| e.as_var())
            .collect();
        for fact in &first.facts {
            let mut vars = BTreeSet::new();
            fact.vars(&mut vars);
            // A quotient can depend on a divisor kept in another saved register.
            if (1..=2).contains(&vars.len())
                && vars.is_subset(&kept)
                && !facts.contains(fact)
                && inc[1..].iter().all(|s| s.facts.contains(fact))
            {
                facts.push(fact.clone());
            }
        }
    }
    Ty {
        regs,
        facts,
        slots,
        fields_dropped: inc.iter().any(|t| t.fields_dropped),
        saved_word: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rv32::{ann, lean};
    use crate::sig::SigCap;
    use crate::syntax::Mode;

    fn unpruned(code: &Code, name: &str, text: &str) -> Fn {
        let ann = ann::parse(text, name).unwrap();
        build_tails(
            code.into(),
            name,
            name,
            &ann,
            vec![],
            CallNames::default(),
            &[],
            &Targets::new(),
            false,
        )
        .unwrap()
    }

    fn var(n: u32) -> Lin {
        Lin::var(Var(n))
    }

    #[test]
    fn a_dead_branch_exposes_a_backward_tail_with_saved_registers() {
        let code = Code {
            base: 0x4200_0000,
            halves: vec![
                0x0113, 0xff01, // addi sp, sp, -16
                0x2623, 0x0081, // sw s0, 12(sp)
                0x0413, 0x0005, // mv s0, a0
                0x006f, 0x0100, // jump to +28
                0x1663, 0x0004, // +16: bnez s0, +28
                0x2403, 0x00c1, // lw s0, 12(sp)
                0x006f, 0x0080, // jump to +32
                0xf06f, 0xff5f, // +28: jump back to +16
                0x0113, 0x0101, // +32: addi sp, sp, 16
                0x8067, 0x0000, // ret
            ],
        };
        let f = unpruned(&code, "f", "#: fn f [] in a0: int(0) stack 16");
        let outcome = f.check(&code);
        assert!(outcome.accepted(), "{:?}", outcome.rejects);

        let ann = ann::parse("#: fn f [x] in a0: int(x) stack 16", "f").unwrap();
        let accepted = build(&code, "f", &ann).is_ok_and(|f| f.check(&code).accepted());
        assert!(!accepted);
    }

    #[test]
    fn unsigned_loads_extract_constant_word_fields() {
        let cases = [
            (4, 0, "-19088744", 0x98, true),
            (4, 1, "-19088744", 0xba, true),
            (4, 2, "-19088744", 0xdc, true),
            (4, 3, "-19088744", 0xfe, true),
            (5, 0, "-19088744", 0xba98, true),
            (5, 2, "-19088744", 0xfedc, true),
            (2, 0, "-19088744", 0xfedcba98u32, true),
            (5, 2, "-19088744", 0xdcfe, false),
            (4, 4, "-19088744", 0x98, false),
            (5, 1, "-19088744", 0xfedc, false),
            (5, 3, "-19088744", 0xfedc, false),
            (0, 3, "-19088744", 0xfe, false),
            (1, 2, "-19088744", 0xfedc, false),
            (4, 0, "x", 0x98, false),
        ];
        for (funct, offset, field, result, accepted) in cases {
            let code = Code {
                base: 0x4200_0000,
                halves: vec![0x0503 | (funct << 12), 5 | (offset << 4), 0x8082],
            };
            let text = format!(
                "#: fn f [p, x]\n#: in a0: int(p)\n\
                 #: borrow p ↦ bytes[8] ro {{0: int({field})}}\n#: out a0: int({result})\n"
            );
            let outcome = unpruned(&code, "f", &text).check(&code);
            assert_eq!(
                outcome.accepted(),
                accepted,
                "{funct}/{offset}: {outcome:?}"
            );
        }
    }

    #[test]
    fn only_isolated_zero_witnessed_facts_are_removed() {
        let code = Code {
            base: 0x4200_0000,
            halves: vec![0x8082],
        };
        let mut f = unpruned(&code, "f", "#: fn f [] stack 0\n");
        f.sig.params = vec![Var(100)];
        f.sig.ins = vec![(Reg(10), var(101))];
        f.sig.out_vars = vec![Var(102)];
        f.sig.outs = vec![(Reg(10), var(103))];
        f.sig.pre = vec![Formula::Ge(var(104))];
        f.sig.post = vec![Formula::Ge(var(105))];
        f.sig.borrow = vec![SigCap {
            guard: Formula::Ge(var(106)),
            kind: CapKind::Bytes {
                base: var(107),
                len: var(108),
                mode: Mode::Ro,
                heap: false,
                fields: BTreeMap::from([(0, var(109))]),
                u8s: BTreeMap::from([(4, var(110))]),
            },
            out_fields: Some(BTreeMap::from([(0, var(111))])),
        }];
        f.loops = vec![Loop {
            head: 0,
            last: 0,
            vars: vec![Var(112)],
            meas: var(113),
            spin: false,
        }];
        let kept_entry = f.reg_var[0].1;
        let bounds: Vec<_> = (100..=125)
            .chain([kept_entry.0])
            .map(|v| Formula::Ge(var(v)))
            .collect();
        let retained = vec![
            Formula::Ge(var(116).add(&var(117)).unwrap()),
            Formula::Ge(var(118).add_const(-1).unwrap()),
            Formula::Ge(var(119).scale(-1).unwrap().add_const(-1).unwrap()),
            Formula::Eq(var(120).add_const(-3).unwrap()),
            Formula::And(vec![
                Formula::Ge(var(121).add_const(-1).unwrap()),
                Formula::Ge(var(121).scale(-1).unwrap()),
            ]),
            Formula::Not(Box::new(Formula::Ge(var(122)))),
            Formula::Or(vec![Formula::Ge(var(123)), Formula::Ge(var(124))]),
            Formula::Dvd(4, var(125).add_const(1).unwrap()),
            Formula::Dvd(4, var(128)),
            Formula::Ge(var(128)),
        ];
        let mut facts = bounds.clone();
        facts.extend(retained.iter().cloned());
        facts.extend([
            Formula::Ge(var(126)),
            Formula::le(&var(126), &Lin::konst((1 << 32) - 1)).unwrap(),
            Formula::And(vec![
                Formula::le(&Lin::konst(-(1 << 31)), &var(127)).unwrap(),
                Formula::Ge(var(127)),
            ]),
        ]);
        f.types = vec![(
            0,
            Ty {
                regs: vec![(10, var(114))],
                facts,
                fields_dropped: false,
                saved_word: None,
                slots: vec![(-4, var(115))],
            },
        )];

        prune_dead_facts(&mut f, (&code).into());

        assert_eq!(f.types[0].1.facts, [bounds, retained].concat());
        assert!(f.dead(&f.types[0].1));
    }

    #[test]
    fn divisibility_witnesses_survive_register_overwrites() {
        // li a1,0; andi a1,a1,3; li a1,0; nop; then fall through or loop.
        let prefix = [0x0593, 0, 0xf593, 0x0035, 0x0593, 0, 0x0013, 0];
        let straight = [0x0013, 0, 0x8067, 0];
        let looping = [0x2673, 0xc000, 0x1ee3, 0xfe06, 0x8067, 0]; // rdcycle a2; bnez a2,-4; ret
        for (tail, text) in [
            (
                &straight[..],
                "#: fn f [] out a1: int(0) where 4 | q stack 0\n",
            ),
            (
                &straight[..],
                "#: fn f [] stack 0\n[at .Lf_10]\n#: join [q] where 4 | (q + 4)\n",
            ),
            (
                &looping[..],
                "#: partial fn f [] stack 0\n[at .Lf_10]\n#: inv [q] where 4 | q\n",
            ),
        ] {
            let code = Code {
                base: 0x4200_0000,
                halves: [&prefix[..], tail].concat(),
            };
            assert!(unpruned(&code, "f", text).check(&code).accepted());
            let checked = crate::rv32::check_code(code, "f", text).unwrap();
            assert!(
                checked.outcome.accepted(),
                "{text}: {:?}",
                checked.outcome.rejects
            );
        }
    }

    #[test]
    fn overwriting_unknown_words_shrinks_the_checked_export() {
        let mut halves = [0x2573, 0xc000, 0x4501].repeat(32); // rdcycle a0; li a0, 0
        halves.extend([0x2573, 0xc000, 0x8082]); // rdcycle a0; ret
        let code = Code {
            base: 0x4200_0000,
            halves,
        };
        let name = "reads";
        let text = "#: fn reads [] out a0: int stack 0\n";
        let before = unpruned(&code, name, text);
        let checked = crate::rv32::check_code(code, name, text).unwrap();
        assert!(checked.outcome.accepted(), "{:?}", checked.outcome.rejects);
        let after = &checked.record;
        let point = 3;
        assert!(
            after.fresh_at(after.ty_at(point).unwrap())
                < before.fresh_at(before.ty_at(point).unwrap())
        );
        let export = |f: &Fn| {
            let outcome = f.check(&checked.code);
            assert!(outcome.accepted(), "{:?}", outcome.rejects);
            lean::module(f, &checked.code, &outcome, None, "Export")
        };
        assert!(export(after).len() * 2 < export(&before).len());
    }

    #[test]
    fn an_overwritten_word_does_not_shift_a_calls_result_variables() {
        check_call_after_discard(&[0x0001]); // nop
    }

    #[test]
    fn a_discarded_csr_read_does_not_shift_a_calls_result_variables() {
        check_call_after_discard(&[0x2073, 0xc000]); // rdcycle zero
    }

    #[test]
    fn a_discarded_load_does_not_shift_a_calls_result_variables() {
        check_call_after_discard(&[0x2003, 0x0041]); // lw zero, 4(sp)
    }

    #[test]
    fn a_chain_of_discarded_reads_does_not_shift_a_calls_result_variables() {
        // rdcycle zero; nop; lw zero, 4(sp); nop
        check_call_after_discard(&[0x2073, 0xc000, 0x0001, 0x2003, 0x0041, 0x0001]);
    }

    fn check_call_after_discard(discard: &[u16]) {
        // Save ra, rdcycle a2, li a2, 0, discard, call, restore ra and sp, ret.
        let mut halves = vec![0x1141, 0xc606, 0x2673, 0xc000, 0x4601];
        halves.extend_from_slice(discard);
        halves.extend([0x00ef, 0x00a0, 0x40b2, 0x0141, 0x8082]);
        let code = Code {
            base: 0x4200_0000,
            halves,
        };
        let entry = code.base + 2 * code.halves.len() as u32;
        let callee_ann = ann::parse(
            "#: fn callee [] out a0: int(2x), a1: int(2y) stack 0",
            "callee",
        )
        .unwrap();
        let callee = Callee {
            name: "callee".into(),
            entry,
            sig: signature("callee", &callee_ann).unwrap(),
            dom: vec![(entry, 6)],
            stops: vec![],
            keeps: None,
        };
        let ann = ann::parse("#: fn caller [] stack 16", "caller").unwrap();
        let before = build_tails(
            (&code).into(),
            "caller",
            "caller",
            &ann,
            vec![callee.clone()],
            CallNames::default(),
            &[],
            &Targets::new(),
            false,
        )
        .unwrap()
        .check(&code);
        assert!(before.accepted(), "unpruned: {:?}", before.rejects);
        let f = build_in(&code, "caller", &ann, vec![callee], CallNames::default()).unwrap();
        let outcome = f.check(&code);
        assert!(outcome.accepted(), "{:?}", outcome.rejects);
    }

    #[test]
    fn an_overwritten_word_does_not_shift_a_fact_only_result() {
        let code = Code {
            base: 0x4200_0000,
            // rdcycle a2; li a2, 0; andi zero, a0, 3; ret
            halves: vec![0x2673, 0xc000, 0x4601, 0x7013, 0x0035, 0x8082],
        };
        let text = "#: fn f [p] in a0: int(p) where 4 | (p - 8) stack 0\n\
                    [at .Lf_0]\n#: join [] a0: int(p) where 4 | (p - 8)\n";
        let checked = crate::rv32::check_code(code, "f", text).unwrap();
        assert!(checked.outcome.accepted(), "{:?}", checked.outcome.rejects);
    }

    #[test]
    fn nc_sum_exports_the_same_bytes() {
        let elf = include_bytes!("../../../../tests/rv32/fixtures/esp32c61.elf");
        let text = include_str!("../../../../tests/rv32/fixtures/nc_sum.ann");
        let code = nocompiler_rv::rv32_elf::function(elf, "nc_sum").unwrap();
        let before = unpruned(&code, "nc_sum", text);
        let checked = crate::rv32::check_function(elf, "nc_sum", text).unwrap();
        let export = |f: &Fn| {
            let outcome = f.check(&code);
            assert!(outcome.accepted(), "{:?}", outcome.rejects);
            lean::module(f, &code, &outcome, None, "Export")
        };
        assert_eq!(export(&checked.record), export(&before));
    }
}
