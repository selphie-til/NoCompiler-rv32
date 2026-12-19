//! A witness that the precondition of an accepted record can hold: a state that is an entry
//! state with the signature's precondition, so that `Meets` says something.
//!
//! `Meets` quantifies over the entry states with the precondition; if none exists (a constraint
//! such as `0 < 0`) it holds for any code. The generated module therefore also states `pre_sat`
//! (`lean.rs`, `lean/NoCompiler/RV32/Sound/Sat.lean`): some state is an entry state with the
//! precondition. Its proof is `Fn.pre_sat` applied to the witness found here, and the kernel
//! decides `Fn.satOk` on it. Nothing in this file is trusted: a wrong witness makes the Lean
//! module fail.
//!
//! The witness is a valuation of the parameters, an sp, an ra and (unit U18b) words of memory.
//!
//! * The valuation satisfies [`Fn::sig_facts`] (the entry constraint and the borrowed ranges
//!   lying in the address space). The facts of `Fn::glob_facts` about the entry values of the kept
//!   registers (unit U15c, `in gp: int(c)`) are not among them: the witness state gives each `in`
//!   register its expression's value, which makes them hold. The Presburger procedure answers satisfiability but gives no
//!   model, so the variables are fixed one at a time: a short list of small values, then, for a
//!   variable that none of them fits, the least (or greatest) value the procedure allows, by
//!   bisection. Each choice keeps the rest satisfiable, so the last one is a model.
//! * The valuation also keeps every read-write range apart from every other capability's range
//!   (`Separated`, a hypothesis of `Meets` that the exit has to give back) and clear of the image
//!   (`Protected`, the premise of `VerifiedImg.hw`: nothing the function may write is a byte of
//!   its code). Both are disjunctions of integer intervals, added to the facts the valuation is
//!   chosen under, so that a signature whose borrowed address is free gets a place away from the
//!   code and the other ranges.
//! * (unit U15a) A read-only range with a constant base and length (a global variable, `Cap.constRange`)
//!   is shared: its bytes may change after every step, so they count as writable for `Protected`, and
//!   it keeps clear of the image too.
//! * Every range keeps clear of the peripheral window (unit U14a: `Sig.Pre` says no capability
//!   meets it), another disjunction of intervals added to the facts. A signature that fixes a range
//!   inside the window has no witness: that is how `safe prove` refuses a peripheral register given
//!   as a borrowed range.
//! * (unit U18b) The precondition reads memory when a borrowed range has word fields: the witness
//!   writes each field's value (its expression under the valuation, modulo 2^32) as a 4-byte
//!   little-endian word at its address ([`field_words`]), every other byte being 0. The valuation
//!   satisfies where each field lies (in [`Fn::sig_facts`]), and a range with fields keeps clear of
//!   the image like a writable one: a field whose value differed from the code bytes under it would
//!   hold in no state that also holds the image. Two fields that ask different values of one byte
//!   have no witness.
//! * ra is `entry + 2 * size`: outside the code and 2-aligned.
//! * sp is 16-aligned, at least `stack`, the stack region below it meets no borrowed range and is
//!   clear of the image and of the window; the first of a few candidates that does.
//!
//! An image with a segment in the window has no witness either (`Protected`: the window's bytes may
//! change, so they count as writable).
//!
//! [`check`] is `Fn.satOk` in Rust, so a witness that Lean would refuse is found here first.

use super::check::{Fn, IO_HI, IO_LO, TWO32};
use crate::formula::Formula;
use crate::lin::{Lin, Var};
use crate::presburger::{self, Verdict};
use crate::sig::CapKind;
use crate::syntax::Mode;
use nocompiler_rv::rv32_elf::{Code, Image};
use std::collections::{BTreeMap, BTreeSet};

/// What `safe prove` says when no witness exists (the rule is `[sig]`).
pub const NONE_FOUND: &str = "the precondition has no satisfying assignment found";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The value of each variable of the valuation (every other variable is 0).
    pub vals: Vec<(u32, i128)>,
    pub sp: u32,
    pub ra: u32,
    /// (unit U18b) Words of memory, `(address, value)`, each 4 bytes little-endian (`Wit.words`;
    /// the first of two that meet wins, as `Wit.mem` writes them from the last).
    pub words: Vec<(u32, u32)>,
}

type Val = BTreeMap<u32, i128>;

fn eval_lin(l: &Lin, v: &Val) -> Option<i128> {
    let mut sum = l.konst;
    for (x, c) in &l.terms {
        sum = sum.checked_add(c.checked_mul(v.get(&x.0).copied().unwrap_or(0))?)?;
    }
    Some(sum)
}

fn holds(f: &Formula, v: &Val) -> Option<bool> {
    Some(match f {
        Formula::True => true,
        Formula::False => false,
        Formula::Ge(e) => eval_lin(e, v)? >= 0,
        Formula::Eq(e) => eval_lin(e, v)? == 0,
        Formula::Dvd(c, e) => eval_lin(e, v)?.rem_euclid(*c) == 0,
        Formula::And(fs) => {
            let mut all = true;
            for g in fs {
                all &= holds(g, v)?;
            }
            all
        }
        Formula::Or(fs) => {
            let mut any = false;
            for g in fs {
                any |= holds(g, v)?;
            }
            any
        }
        Formula::Not(g) => !holds(g, v)?,
    })
}

fn sat(hyps: &[Formula]) -> bool {
    presburger::prove(hyps, &Formula::False) == Verdict::Refuted
}

fn is(x: Var, c: i128) -> Option<Formula> {
    Some(Formula::Eq(Lin::var(x).add_const(c.checked_neg()?)?))
}

/// `x ≤ m`.
fn at_most(x: Var, m: i128) -> Option<Formula> {
    Some(Formula::Ge(Lin::konst(m).sub(&Lin::var(x))?))
}

/// `x ≥ m`.
fn at_least(x: Var, m: i128) -> Option<Formula> {
    Some(Formula::Ge(Lin::var(x).add_const(m.checked_neg()?)?))
}

const SMALL: [i128; 22] = [
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    12,
    16,
    32,
    64,
    100,
    128,
    256,
    1000,
    1024,
    4096,
    1 << 16,
    1 << 24,
    1 << 31,
];

/// A value for `x` that keeps `fixed` satisfiable.
fn pick(fixed: &[Formula], x: Var) -> Option<i128> {
    let with = |extra: Option<Formula>| -> Option<bool> {
        let mut h = fixed.to_vec();
        h.push(extra?);
        Some(sat(&h))
    };
    for c in SMALL {
        if with(is(x, c))? {
            return Some(c);
        }
    }
    const B: i128 = 1 << 40;
    if !with(at_most(x, -B))? {
        // bounded below: the least value is the one `x ≤ m` first allows
        if !with(at_most(x, B))? {
            return None;
        }
        let (mut lo, mut hi) = (-B, B);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if with(at_most(x, mid))? {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        return Some(hi);
    }
    if !with(at_least(x, B))? {
        // bounded above: the greatest value `x ≥ m` still allows
        let (mut lo, mut hi) = (-B, B);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if with(at_least(x, mid))? {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        return Some(lo);
    }
    None
}

/// A valuation satisfying `facts`, if one is found.
fn model(facts: &[Formula], vars: &[Var]) -> Option<Val> {
    let mut fixed = facts.to_vec();
    if !sat(&fixed) {
        return None;
    }
    let mut v = Val::new();
    for &x in vars {
        let c = pick(&fixed, x)?;
        fixed.push(is(x, c)?);
        v.insert(x.0, c);
    }
    Some(v)
}

/// Many code segments can exhaust the symbolic search even for two parameters.
/// Try the same small candidates directly, at most SMALL.len() squared valuations.
/// Every constraint must evaluate successfully, including all image exclusions.
fn small_model(facts: &[Formula], vars: &[Var]) -> Option<Val> {
    if vars.len() > 2 {
        return None;
    }
    for mut index in 0..SMALL.len().pow(vars.len() as u32) {
        let mut v = Val::new();
        for x in vars {
            v.insert(x.0, SMALL[index % SMALL.len()]);
            index /= SMALL.len();
        }
        if facts.iter().all(|f| holds(f, &v) == Some(true)) {
            return Some(v);
        }
    }
    None
}

/// The segments of an image, each `(base, bytes)`: what `Protected` is about, one segment at a
/// time (`Code` is a list of segments in Lean; a single function's image has one).
fn segments(image: &Image) -> Vec<(i128, i128)> {
    image
        .ranges()
        .into_iter()
        .map(|(b, n)| (i128::from(b), i128::from(n)))
        .collect()
}

/// The capability has word fields (`Fn.hasFields`).
fn has_fields(c: &crate::sig::SigCap) -> bool {
    matches!(&c.kind, CapKind::Bytes { fields, .. } if !fields.is_empty())
}

/// (Unit U18b) The words the fields of the borrowed ranges read under the valuation `v`: for each
/// word field, in the order of the borrows and then of the offsets, its address `base + off` and
/// its value modulo 2^32.
pub fn field_words(f: &Fn, v: &Val) -> Result<Vec<(u32, u32)>, String> {
    let mut out = Vec::new();
    for c in &f.sig.borrow {
        let CapKind::Bytes { base, fields, .. } = &c.kind else {
            continue;
        };
        for (off, ty) in fields {
            let a = eval_lin(base, v)
                .and_then(|b| b.checked_add(*off))
                .ok_or("overflow")?;
            let a = u32::try_from(a).map_err(|_| "a field lies outside the address space")?;
            let x = eval_lin(ty, v).ok_or("overflow")?.rem_euclid(TWO32) as u32;
            out.push((a, x));
        }
    }
    Ok(out)
}

/// The 4-byte little-endian word at `a` of the memory `Wit.mem` builds from `words` (the first
/// of two words that meet wins; every other byte is 0).
fn read_word(words: &[(u32, u32)], a: u32) -> u32 {
    let byte = |x: u32| -> u8 {
        words
            .iter()
            .find_map(|&(wa, wv)| {
                let i = x.wrapping_sub(wa);
                (i < 4).then(|| wv.to_le_bytes()[i as usize])
            })
            .unwrap_or(0)
    };
    u32::from_le_bytes([
        byte(a),
        byte(a.wrapping_add(1)),
        byte(a.wrapping_add(2)),
        byte(a.wrapping_add(3)),
    ])
}

/// `Fn.satOk` of the Lean file, for the valuation `v`, sp and ra, with `code` the image the
/// writable bytes must stay clear of: a function that calls nothing.
pub fn check(f: &Fn, v: &Val, sp: u32, ra: u32, code: &Code) -> Result<(), String> {
    check_in(f, v, sp, ra, &single(code))
}

fn single(code: &Code) -> Image {
    Image {
        segs: vec![code.clone()],
    }
}

/// `Fn.satOkIn` for the region `D = fullDom`: the same, over the segments of `image`, with ra
/// outside the whole region of the function and its callees.
pub fn check_in(f: &Fn, v: &Val, sp: u32, ra: u32, image: &Image) -> Result<(), String> {
    let ev = |l: &Lin| eval_lin(l, v).ok_or_else(|| "overflow".to_string());
    // the entry registers: ra, sp, then the first `in` of a register, else 0
    let reg = |r: u8| -> Option<u32> {
        Some(match r {
            0 => 0,
            1 => ra,
            2 => sp,
            _ => match f.sig.ins.iter().find(|(q, _)| q.0 == r) {
                Some((_, e)) => eval_lin(e, v)?.rem_euclid(TWO32) as u32,
                None => 0,
            },
        })
    };
    for (r, e) in &f.sig.ins {
        let have = reg(r.0).ok_or("overflow")? as i128;
        if have != ev(e)?.rem_euclid(TWO32) {
            return Err(format!(
                "the entry registers contradict each other (x{} is not its `in` value)",
                r.0
            ));
        }
    }
    for p in &f.sig.pre {
        if !holds(p, v).ok_or("overflow")? {
            return Err("the entry constraint fails".into());
        }
    }
    let stack = f.sig.stack;
    if stack > sp as i128 {
        return Err("the stack does not fit below sp".into());
    }
    let segs = segments(image);
    // (base, length, read-write, kept off the code: read-write, a constant range or with fields)
    let mut ranges: Vec<(i128, i128, bool, bool)> = Vec::new();
    for c in f.sig.borrow.iter().chain(&f.sig.take) {
        let shared = const_range(c) || has_fields(c);
        let CapKind::Bytes {
            base, len, mode, ..
        } = &c.kind
        else {
            return Err("a token capability".into());
        };
        let (b, n) = (ev(base)?, ev(len)?);
        if b < 0 || n < 0 || b + n > TWO32 {
            return Err("a borrowed range leaves the address space".into());
        }
        let clear = stack == 0 || n == 0 || b + n <= sp as i128 - stack || sp as i128 <= b;
        if !clear {
            return Err("a borrowed range meets the stack region".into());
        }
        if !(n == 0 || b + n <= IO_LO || IO_HI <= b) {
            return Err("a borrowed range meets the peripheral window".into());
        }
        ranges.push((b, n, *mode == Mode::Rw, *mode == Mode::Rw || shared));
    }
    if !(stack == 0 || sp as i128 <= IO_LO || IO_HI + stack <= sp as i128) {
        return Err("the stack region meets the peripheral window".into());
    }
    // `Separated`: a read-write range meets no other capability's range
    for (i, &(b, n, rw, _)) in ranges.iter().enumerate() {
        for (j, &(b2, n2, _, _)) in ranges.iter().enumerate() {
            if i != j && rw && !(n == 0 || n2 == 0 || b + n <= b2 || b2 + n2 <= b) {
                return Err("a read-write range meets another borrowed range".into());
            }
        }
    }
    // `Protected`: no byte the run may write, nor a byte of a shared range, is a byte of any segment
    // of the image
    for &(cb, cn) in &segs {
        if cb + cn > TWO32 {
            return Err("the image wraps around the address space".into());
        }
        for &(b, n, _, prot) in &ranges {
            if prot && !(n == 0 || b + n <= cb || cb + cn <= b) {
                return Err(
                    "a read-write or constant range, or a range with fields, meets the function's code"
                        .into(),
                );
            }
        }
        if !(stack == 0 || sp as i128 <= cb || cb + cn + stack <= sp as i128) {
            return Err("the stack region meets the function's code".into());
        }
        if !(cb + cn <= IO_LO || IO_HI <= cb) {
            return Err("the image meets the peripheral window".into());
        }
    }
    if sp % 16 != 0 || ra % 2 != 0 {
        return Err("sp or ra misaligned".into());
    }
    for (b, n) in f.full_dom() {
        if (ra.wrapping_sub(b) as u64) < n {
            return Err("ra is inside the code".into());
        }
    }
    // (unit U18b) every field holds in the memory of the words
    let words = field_words(f, v)?;
    for c in &f.sig.borrow {
        let CapKind::Bytes {
            base, len, fields, ..
        } = &c.kind
        else {
            continue;
        };
        let (b, n) = (ev(base)?, ev(len)?);
        for (off, ty) in fields {
            let a = b + off;
            if !(off + 4 <= n && a.rem_euclid(4) == 0 && 0 <= a && a + 4 <= TWO32) {
                return Err(format!(
                    "the word field at offset {off} does not lie, aligned, in its range"
                ));
            }
            if i128::from(read_word(&words, a as u32)) != ev(ty)?.rem_euclid(TWO32) {
                return Err(format!(
                    "the word field at offset {off} does not hold: another field asks another value of its bytes"
                ));
            }
        }
    }
    Ok(())
}

/// `Cap.constRange`: an unguarded byte range whose base and length are constants (unit U15a, a global
/// variable). Its bytes are shared (`Sig.sharedRegions`): they may change after every step.
pub fn const_range(c: &crate::sig::SigCap) -> bool {
    c.guard == Formula::True
        && matches!(&c.kind, CapKind::Bytes { base, len, .. } if base.is_const() && len.is_const())
}

/// The facts that keep the read-write ranges apart from the other ranges; them, the constant ranges
/// and (unit U18b) the ranges with fields apart from every segment; every range off the
/// peripheral window, as disjunctions of integer intervals (`Separated`, `Protected` and the window
/// conjunct of `Sig.Pre`); and (unit U18c) the ranges with fields apart from each other. `Sig.Pre`
/// lets two read-only ranges share bytes, but two fields at one word ask it two values unless they
/// agree, so a witness search that let them meet would pick a memory no witness can write
/// (`modem_clock_coex_configure`: `c`'s field at + 0 is `h`, `h`'s is MODEM_SYSCON's base). This
/// only steers the search; Lean's `pre_sat` checks the witness found.
fn apart_facts(f: &Fn, image: &Image) -> Option<Vec<Formula>> {
    let segs = segments(image);
    let ranges: Vec<(&Lin, &Lin, bool, bool, bool)> = f
        .sig
        .borrow
        .iter()
        .chain(&f.sig.take)
        .filter_map(|c| match &c.kind {
            CapKind::Bytes {
                base, len, mode, ..
            } => Some((
                base,
                len,
                *mode == Mode::Rw,
                *mode == Mode::Rw || const_range(c) || has_fields(c),
                has_fields(c),
            )),
            CapKind::Token(_) => None,
        })
        .collect();
    let mut out = Vec::new();
    for &(b, n, ..) in &ranges {
        out.push(Formula::or(vec![
            Formula::Eq(n.clone()),
            Formula::le(&b.add(n)?, &Lin::konst(IO_LO))?,
            Formula::le(&Lin::konst(IO_HI), b)?,
        ]));
    }
    for (i, &(b, n, rw, prot, fields)) in ranges.iter().enumerate() {
        if !prot {
            continue;
        }
        let end = b.add(n)?;
        for &(cb, cn) in &segs {
            out.push(Formula::or(vec![
                Formula::Eq(n.clone()),
                Formula::le(&end, &Lin::konst(cb))?,
                Formula::le(&Lin::konst(cb + cn), b)?,
            ]));
        }
        for (j, &(b2, n2, _, _, fields2)) in ranges.iter().enumerate() {
            if i != j && (rw || fields && fields2) {
                out.push(Formula::or(vec![
                    Formula::Eq(n.clone()),
                    Formula::Eq(n2.clone()),
                    Formula::le(&end, b2)?,
                    Formula::le(&b2.add(n2)?, b)?,
                ]));
            }
        }
    }
    Some(out)
}

/// Find a witness for the accepted record `f` of the code `code`, or say why not (`Err` starts
/// with [`NONE_FOUND`]).
pub fn find(f: &Fn, code: &Code) -> Result<Witness, String> {
    find_in(f, &single(code))
}

/// Find a witness for the accepted record `f`, run in the image `image` (the segments of its
/// closed set): the read-write ranges and the stack keep clear of every segment, and ra is outside
/// the region of the function and its callees.
pub fn find_in(f: &Fn, image: &Image) -> Result<Witness, String> {
    let none = |why: &str| format!("{NONE_FOUND} ({why})");
    let mut facts = f.sig_facts();
    if presburger::prove(&facts, &Formula::False) == Verdict::Proved {
        return Err(none(
            "the entry constraint and the borrowed ranges contradict each other",
        ));
    }
    let apart = apart_facts(f, image).ok_or_else(|| none("overflow"))?;
    facts.extend(apart);
    if presburger::prove(&facts, &Formula::False) == Verdict::Proved {
        return Err(none(
            "no assignment keeps the read-write ranges apart from each other and from the code, and every range off the peripheral window",
        ));
    }
    let mut vars: BTreeSet<Var> = f.sig.params.iter().copied().collect();
    for g in &facts {
        g.vars(&mut vars);
    }
    let vars: Vec<Var> = vars.into_iter().collect();
    let v = model(&facts, &vars)
        .or_else(|| small_model(&facts, &vars))
        .ok_or_else(|| none("no value found for the parameters"))?;
    // ra: the end of the function's own code if that is outside the whole region, else the end of
    // another segment, else the first address after all of them
    let mut ras = Vec::new();
    if f.rom_frame().is_some() {
        // Prefer observed ROM return PCs over padding after the restore fragment.
        match f.entry {
            0x4002_50d6 => ras.push(0x4002_5474),
            0x4002_5340 => ras.extend([0x4002_54a6, 0x4002_54e8]),
            0x4002_5368 => ras.push(0x4002_552e),
            0x4002_5394 => ras.push(0x4002_5576),
            0x4002_53ac => ras.push(0x4002_559a),
            0x4002_542c => ras.push(0x4001_cf32),
            0x4002_5512 => ras.push(0x4001_d2b8),
            _ => {}
        }
    }
    ras.push(f.pc_of(f.size));
    for (b, n) in image.ranges() {
        if let Ok(e) = u32::try_from(b + n) {
            ras.push(e);
        }
    }
    let ra = ras
        .into_iter()
        .find(|ra| {
            ra % 2 == 0
                && f.full_dom()
                    .iter()
                    .all(|&(b, n)| (ra.wrapping_sub(b) as u64) >= n)
        })
        .ok_or_else(|| none("no address outside the code for ra"))?;
    let mut sps: Vec<u32> = vec![0x4082_0000];
    let stack = f.sig.stack.max(0);
    let mut ends = vec![];
    for c in f.sig.borrow.iter().chain(&f.sig.take) {
        if let CapKind::Bytes { base, len, .. } = &c.kind
            && let (Some(b), Some(n)) = (eval_lin(base, &v), eval_lin(len, &v))
        {
            ends.push(b + n);
        }
    }
    let up = |x: i128| x.div_euclid(16) * 16 + if x.rem_euclid(16) == 0 { 0 } else { 16 };
    sps.push(u32::try_from(up(stack)).unwrap_or(0));
    for e in ends {
        if let Ok(s) = u32::try_from(up(e + stack)) {
            sps.push(s);
        }
    }
    sps.push(0xffff_fff0);
    let mut last = String::new();
    for sp in sps {
        match check_in(f, &v, sp, ra, image) {
            Ok(()) => {
                let vals = v.iter().map(|(x, c)| (*x, *c)).collect();
                let words = field_words(f, &v).map_err(|e| none(&e))?;
                return Ok(Witness {
                    vals,
                    sp,
                    ra,
                    words,
                });
            }
            Err(e) => last = e,
        }
    }
    Err(none(&last))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_search_checks_both_parameters_and_all_exclusions() {
        let x = Var(0);
        let y = Var(1);
        let mut facts = vec![is(x, 12).unwrap(), is(y, 1 << 31).unwrap()];
        let v = small_model(&facts, &[x, y]).unwrap();
        assert_eq!((v[&0], v[&1]), (12, 1 << 31));
        facts.push(at_most(y, 4096).unwrap());
        assert!(small_model(&facts, &[x, y]).is_none());
        assert!(small_model(&[], &[x, y, Var(2)]).is_none());
    }
}
