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
    CallNames, Callee, Effect, Fn, KEPT, Loop, Reject, Rule, Ty, effect, fetch, target_of,
};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, Var};
use crate::sig::{self, Scope};
use crate::syntax::{Annot, SInv, SRegTy, parse_annot_for};
use crate::target::Target;
use nocompiler_rv::rv32::Decoded;
use nocompiler_rv::rv32_elf::Code;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

type Rejects = Vec<Reject>;

fn ann_err(line: usize, msg: impl Into<String>) -> Reject {
    Reject {
        rule: Rule::Annotation,
        offset: None,
        line: Some(line),
        msg: msg.into(),
    }
}

fn ann_err_at(line: usize, k: usize, msg: impl Into<String>) -> Reject {
    Reject {
        rule: Rule::Annotation,
        offset: Some(2 * k as u32),
        line: Some(line),
        msg: msg.into(),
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
    let plain = build_tails(
        code,
        name,
        sig_name,
        ann,
        callees.clone(),
        call_names.clone(),
        stop_table,
        false,
    );
    if stop_table.is_empty() || plain.as_ref().is_ok_and(|f| f.stops.is_empty()) {
        return plain.map(with_callee_stops);
    }
    let ended = build_tails(
        code, name, sig_name, ann, callees, call_names, stop_table, true,
    );
    let f = if ended.is_ok() || plain.is_err() {
        ended
    } else {
        plain
    };
    f.map(with_callee_stops)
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
    code: &Code,
    name: &str,
    sig_name: &str,
    ann: &Ann,
    callees: Vec<Callee>,
    call_names: CallNames,
    stop_table: &[(u32, String)],
    stop_tails: bool,
) -> Result<Fn, Rejects> {
    let size = code.halves.len();
    let entry = code.base;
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
    let mut insns: Vec<(usize, Decoded)> = Vec::new();
    let mut k = 0;
    while k < size {
        match fetch(code, k) {
            Some(d) if k + usize::from(d.len) / 2 <= size => {
                insns.push((k, d));
                k += usize::from(d.len) / 2;
            }
            Some(_) => {
                errs.push(Reject::at(
                    Rule::Points,
                    k,
                    "the instruction runs past the end of the function",
                ));
                break;
            }
            None => {
                errs.push(Reject::at(
                    Rule::Points,
                    k,
                    "the parcels here do not decode to an RV32IMC instruction",
                ));
                break;
            }
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    let starts: BTreeSet<usize> = insns.iter().map(|(k, _)| *k).collect();
    // (U20b) the calls that go to a stop, as the instructions read (the types decide each below):
    // control does not go on after them
    let stop_calls: BTreeSet<usize> = super::call_sites(code)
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
            _ => vec![],
        }
    };
    // every successor of an instruction (the next one included, where control continues)
    let succ_all = |k: usize, d: &Decoded| -> Vec<usize> {
        let next = k + usize::from(d.len) / 2;
        let mut v = succ_targets(k, d);
        if !stop_calls.contains(&k)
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
            .flat_map(|(_, d)| match effect(&d.instr) {
                Effect::Write(rd, _) | Effect::Load(_, rd, _, _) | Effect::Auipc(rd, _) => vec![rd],
                // a call leaves only sp, gp, tp and s0 to s11 as they were (`afterCall`)
                Effect::Call => (1u8..32).filter(|r| !KEPT[1..].contains(r)).collect(),
                _ => vec![],
            })
            .collect()
    };

    // ---- the annotations of the points ----
    let mut at: BTreeMap<usize, Vec<&AnnText>> = BTreeMap::new();
    for b in &ann.blocks {
        if b.offset % 2 != 0 || b.offset as usize / 2 >= size {
            errs.push(ann_err(
                b.line,
                format!(
                    "{}: offset {:#x} is not an instruction of the function ({} bytes)",
                    b.label,
                    b.offset,
                    2 * size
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
    let reach = |j: usize| -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![j];
        while let Some(x) = todo.pop() {
            let Some(d) = insn_at.get(&x) else { continue };
            if seen.insert(x) {
                todo.extend(succ_all(x, d));
            }
        }
        seen
    };
    let mut tails: Vec<Vec<usize>> = Vec::new();
    for (k, d) in &insns {
        for j in succ_targets(*k, d) {
            if j > *k || loops.iter().any(|l| l.head == j) {
                continue;
            }
            let c = reach(j);
            let t: Vec<usize> = c.iter().copied().collect();
            if !c.contains(k) && !tails.contains(&t) {
                tails.push(t);
            }
        }
    }
    // the order the types are made in: the rank's (`Fn.rk`), outside more tails first, then by
    // index, so that every edge but a loop's goes to a later point
    let mut order: Vec<usize> = insns.iter().map(|(k, _)| *k).collect();
    order.sort_by_key(|k| {
        let inside: Vec<bool> = tails.iter().map(|t| t.contains(k)).collect();
        (inside, *k)
    });
    let pos: BTreeMap<usize, usize> = order.iter().enumerate().map(|(i, k)| (*k, i)).collect();
    let later = |k: usize, kp: usize| match (pos.get(&k), pos.get(&kp)) {
        (Some(a), Some(b)) => b > a,
        _ => kp > k,
    };

    let fresh = names.len() as u32;
    let f0 = Fn {
        name: name.to_string(),
        sig,
        entry,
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
    let stop_of = |k: usize, ty: &Ty, d: &Decoded| -> Option<(u32, String)> {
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
    let pass = |dropped: &BTreeMap<usize, BTreeSet<i128>>| {
        let mut errs: Rejects = Vec::new();
        let mut incoming: BTreeMap<usize, Vec<Ty>> = BTreeMap::new();
        incoming.entry(0).or_default().push(f0.init_ty());
        let mut backs: Vec<(usize, Ty)> = Vec::new();
        let mut types: Vec<(usize, Ty)> = Vec::new();
        let mut stops: BTreeMap<u32, String> = BTreeMap::new();
        for k in &order {
            let d = insn_at[k];
            let inc = incoming.remove(k).unwrap_or_default();
            // the edges from dead types (U11) do not weaken the type here; a point that only
            // they reach is dead itself, and so are the points after it
            let all_dead = !inc.is_empty() && inc.iter().all(Ty::is_bottom);
            let inc: Vec<Ty> = inc.into_iter().filter(|t| !t.is_bottom()).collect();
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
                    annotated_ty(&f0, r, &inc, &written, dropped.get(k))
                }
                None => match inc.as_slice() {
                    [one] => one.clone(),
                    [] => {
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
            // (U20b) a stop ends the path: the instruction after a call is reached by no edge from it
            if let Some((t, n)) = stop_of(*k, &ty, d) {
                stops.insert(t, n);
                let next = k + usize::from(d.len) / 2;
                if matches!(effect(&d.instr), Effect::Call) && later(*k, next) {
                    incoming.entry(next).or_default().push(Ty::bottom());
                }
                types.push((*k, ty));
                continue;
            }
            // the successors, for the points after this one (the side conditions are checked later)
            if !matches!(effect(&d.instr), Effect::Ret | Effect::Reject) {
                match f0.succs(*k, &ty, d, false) {
                    Ok(outs) => {
                        let branch = matches!(effect(&d.instr), Effect::Branch(..));
                        for (kp, sp) in outs {
                            // a branch whose facts contradict the type's: the edge is never
                            // taken (`edgeOk` accepts it, U11)
                            let dead = branch && f0.dead(&sp);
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
                    }
                    // a call that has no type after it (no such callee, a parameter with no
                    // register) cannot be told apart from dead code below: say it here
                    Err(r) if matches!(effect(&d.instr), Effect::Call) => {
                        errs.push(r);
                        break;
                    }
                    Err(_) => {}
                }
            }
            types.push((*k, ty));
        }
        types.sort_by_key(|(k, _)| *k);
        (types, backs, errs, stops)
    };
    let mut dropped: BTreeMap<usize, BTreeSet<i128>> = BTreeMap::new();
    let mut round = 0;
    let (types, stops) = loop {
        let (types, backs, errs, stops) = pass(&dropped);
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
        round += 1;
        if !changed || round >= 8 {
            break (types, stops);
        }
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
    Ty {
        regs,
        facts: r.facts.clone(),
        slots,
    }
}
