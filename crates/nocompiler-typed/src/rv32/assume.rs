//! The screen an assumed callee's bytes pass before its contract may be assumed (units U9c, U14d,
//! U15d).
//!
//! `safe prove ... --assume SYM=FILE.ann` makes the theorem say: if `SYM`, run on its own bytes,
//! meets the signature in `FILE.ann`, then the proved functions meet theirs. Nothing here checks
//! that contract; the screen only looks for ways the hypothesis would visibly be false, and
//! refuses the callee when it finds one, so that a proof is not built on a hypothesis that no
//! machine state satisfies. It is a Rust heuristic over the callee's disassembly. It is not a
//! proof, and a callee that passes may still touch a peripheral through a pointer, run forever in
//! a loop, or break its signature in any other way.
//!
//! What it checks, on the instructions of the symbol's range (`size` bytes from the entry):
//!
//! 1. every parcel decodes to an instruction the model has (a literal pool, data or an
//!    unsupported instruction ends the screen), and every CSR instruction (decoded since unit U19a)
//!    is one the checker has a rule for ([`check::csr_refusal`]: it reads only a CSR of `csrRead`,
//!    unit U19b, and writes only `mintthresh`, unit U19c, as `InstrOk` asks). Any other gets the run
//!    stuck in the model;
//! 2. no call (`jal ra`, `jalr ra`), no other `jal`/`jalr` with a link register and no jump
//!    through a register except `ret` (`jalr x0, 0(ra)`): the contract is stated on the callee's
//!    own region, and a call or a tail call leaves it. (Unit U20c, design question 8 (a)) A call
//!    or jump to a stop (`jal ra` or `jal x0` to its address, or `auipc r` then `jalr ra` or
//!    `jalr x0` through `r`, which nothing else jumps to) ends its path: the screen returns the
//!    stops reached from the entry, and the hypothesis states `MeetsStop` with them;
//! 3. every branch and jump lands on an instruction inside the range, and control cannot fall
//!    off the end;
//! 4. a `ret` is reachable from the entry, and from every instruction reachable from the entry
//!    some `ret` or call to a stop is reachable (so there is no path into a loop that cannot exit,
//!    a trap or `j .`);
//! 5. every load or store whose address is a known constant (`lui`, `auipc`, `addi` and `add` of
//!    known constants, followed along the paths from the entry; [`consts`]) and touches the
//!    peripheral window `[IO_LO, IO_HI)` is one the model has a step for (unit U14a): a 4-aligned
//!    `lw` of a word of the window, or a 4-aligned `sw` of a word apart from every block of
//!    `ioDeny` ([`check::io_deny`]). Any other access (a byte or half-word, a word that runs past
//!    the window's end, a store into a denied block) gets the run stuck in the model, so the
//!    contract could not hold (P5 of docs/rv32/phase5-widening-design.md);
//! 6. no load at a constant address (in the window, item 5, or in a global variable, item 8) is
//!    inside a loop (between a backward branch or jump and its target): every read of the window,
//!    and since unit U15a of a global variable, is an arbitrary word in the model, so a loop that
//!    waits for a status bit or a flag may never end, and the contract, which says the callee
//!    returns, could not hold. A value read once before a loop is not looked at. (unit U19b) The
//!    same holds of a CSR read: no CSR instruction that reads its CSR is inside a loop. (Unit U23c)
//!    Not for a `partial` signature: its hypothesis `MeetsP` does not say that the callee returns,
//!    so a waiting loop does not make it false (item 4 still asks for a way out of every loop);
//! 7. (unit U15d) no instruction reachable from the entry writes gp (`Effect::writes_gp`). This is
//!    the checker's rule `[gp]` applied to the callee's bytes: ESP-IDF's interrupt entry does not
//!    set gp and its handlers address global variables from it. A callee that writes gp and puts it
//!    back may still meet its contract, so this item is a policy, not a sign that the contract is
//!    false;
//! 8. (unit U15d) every load or store whose address is a known constant and that misses the window
//!    lies, every byte, inside the signature's global variables (its borrows whose base and length
//!    are numbers, `Cap.constRange`; the ranges `global SYM ro|rw` expands to), inside read-write
//!    ones for a store, and is aligned to its width. Any other such access is outside every range
//!    the contract lets the callee touch (the window is item 5; a constant is no stack address and,
//!    as far as the screen looks, in no buffer a parameter names), or gets the run stuck
//!    (misaligned), so the contract could not hold. gp counts as the constant of the signature's
//!    `in gp: int(N)` (unit U15c), which item 7 keeps for the whole run; without that clause gp is
//!    any word, and a load or store at gp plus a constant is refused (its address is outside the
//!    signature's ranges for some gp).
//!
//! Item 4 is a graph property of the instructions. A loop with an exit passes it whether or not
//! it terminates, so "always returns" is not established. Items 5 and 8 see only constant
//! addresses (gp included): an access through a pointer the callee is given or loads, or through
//! an index, is not seen. Item 8 does not read the entry constraint, so it refuses a constant that a
//! parameter's buffer would hold.

use super::check::{self, Dom, Effect, Form, GP, IO_HI, IO_LO, effect, fetch, target_of};
use crate::sig::{CapKind, Sig};
use crate::syntax::Mode;
use nocompiler_rv::rv32::Instr;
use nocompiler_rv::rv32_elf::Code;

/// What the screen checks, for the message of a refusal and the documentation.
pub const WHAT: &str = "every parcel decodes, and every CSR instruction reads only a CSR of csrRead and writes only mintthresh; no call, tail call or jump through a register (only `ret`, and a call or jump to a stop, abort or __assert_func of the image, which ends the path); every branch and jump lands inside the symbol and control cannot run off its end; a `ret` is reachable and from every reachable instruction a `ret` or a stop is reachable; every load or store at a constant address in the peripheral window 0x60000000..0x600cffff is a 4-aligned `lw`, or a 4-aligned `sw` outside the blocks of ioDeny; no load at a constant address (the window or a global variable) and no CSR read is inside a loop, unless the signature is `partial` (its hypothesis does not say that the callee returns); no instruction writes gp; every other load or store at a constant address (gp is the constant of `in gp`; without it a gp-relative access is refused) is aligned and lies inside the signature's global variables (constant-range borrows), read-write ones for a store. It is a heuristic over the disassembly, not a proof";

/// The region the assumed contract is about: the symbol's own bytes.
pub fn dom(code: &Code) -> Dom {
    vec![(code.base, 2 * code.halves.len() as u64)]
}

/// `Ok` when the callee, with the signature of its `.ann`, passes the screen, with the stops of
/// `stop_table` (address, name) that it calls or jumps to on a path from the entry (unit U20c), in
/// increasing order of the address; `Err` says which instruction fails which item.
pub fn screen(
    code: &Code,
    sig: &Sig,
    stop_table: &[(u32, String)],
) -> Result<Vec<(u32, String)>, String> {
    let size = code.halves.len();
    let entry = code.base;
    let at = |k: usize| format!("{:#010x} (+{:#x})", entry.wrapping_add(2 * k as u32), 2 * k);
    // the instructions, in order
    let mut insns = Vec::new();
    let mut k = 0;
    while k < size {
        match fetch(code, k) {
            Some(d) if k + usize::from(d.len) / 2 <= size => {
                insns.push((k, d));
                k += usize::from(d.len) / 2;
            }
            _ => {
                return Err(format!(
                    "the bytes at {} do not decode to an RV32IMC instruction inside the symbol (a literal pool, data, or an instruction the model lacks); the screen cannot see what the function does",
                    at(k)
                ));
            }
        }
    }
    if insns.is_empty() {
        return Err("the symbol has no bytes".into());
    }
    let index_of = |k: usize| insns.iter().position(|(j, _)| *j == k);
    let pc = |k: usize| entry.wrapping_add(2 * k as u32);
    let stop_named = |t: u32| stop_table.iter().find(|(a, _)| *a == t).cloned();
    // successors, as indices into `insns`; a `ret` and a call or jump to a stop have none
    let mut succs: Vec<Vec<usize>> = Vec::new();
    let mut rets: Vec<usize> = Vec::new();
    // (U20c) the calls and jumps to a stop: the index, the stop, and whether it goes through a
    // register that the `auipc` just before it set
    let mut stop_calls: Vec<(usize, (u32, String), bool)> = Vec::new();
    for (n, (k, d)) in insns.iter().enumerate() {
        // (U20c) a call or jump to a stop ends its path
        let to_stop = match d.instr {
            Instr::Jal(rd, off) if rd.0 <= 1 => {
                stop_named(pc(*k).wrapping_add(off.signed() as u32)).map(|st| (st, false))
            }
            Instr::Jalr(rd, rs1, off) if rd.0 <= 1 && n > 0 => {
                let (j, ref p) = insns[n - 1];
                match effect(&p.instr) {
                    Effect::Auipc(r, imm) if r == rs1.0 && r != 0 => stop_named(
                        pc(j)
                            .wrapping_add(imm << 12)
                            .wrapping_add(off.signed() as u32)
                            & !1,
                    )
                    .map(|st| (st, true)),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some((st, through)) = to_stop {
            stop_calls.push((n, st, through));
            succs.push(vec![]);
            continue;
        }
        let next = (n + 1 < insns.len()).then_some(n + 1);
        let fall = |why: &str| {
            next.ok_or_else(|| {
                format!(
                    "control runs off the end of the symbol after {} ({why})",
                    at(*k)
                )
            })
        };
        let jump_to = |off: i32, what: &str| {
            target_of(entry, size, *k, off)
                .and_then(index_of)
                .ok_or_else(|| {
                    format!(
                        "the {what} at {} goes outside the symbol (or into the middle of an instruction); a contract on the callee's own bytes cannot cover where it goes",
                        at(*k)
                    )
                })
        };
        let s = match d.instr {
            Instr::Csr(..) if check::csr_refusal(&d.instr).is_some() => {
                return Err(format!(
                    "the CSR instruction `{}` at {}: {}; the model has no step for it, so the contract could not hold",
                    d.instr.asm(entry.wrapping_add(2 * *k as u32)),
                    at(*k),
                    check::csr_refusal(&d.instr).unwrap_or_default()
                ));
            }
            Instr::Jal(rd, off) if rd.0 == 0 => vec![jump_to(off.signed(), "jump")?],
            Instr::Jal(rd, _) => {
                return Err(format!(
                    "the `jal` at {} writes {}: it is a call; the contract is stated on the callee's own region, which a call leaves",
                    at(*k),
                    if rd.0 == 1 { "ra" } else { "a link register" }
                ));
            }
            Instr::Jalr(rd, rs1, off) if rd.0 == 0 && rs1.0 == 1 && off.signed() == 0 => {
                rets.push(n);
                vec![]
            }
            Instr::Jalr(..) => {
                return Err(format!(
                    "the `jalr` at {} is a call or a jump through a register (only `ret` is allowed); the screen cannot establish its destination",
                    at(*k)
                ));
            }
            Instr::Branch(_, _, _, off) => {
                vec![jump_to(off.signed(), "branch")?, fall("a branch")?]
            }
            _ => vec![fall("an instruction")?],
        };
        succs.push(s);
    }
    if rets.is_empty() {
        return Err("no `ret` (jalr x0, 0(ra)) in the symbol: it has no return path".into());
    }
    // reachable from the entry
    let mut reach = vec![false; insns.len()];
    let mut stack = vec![0usize];
    while let Some(n) = stack.pop() {
        if !std::mem::replace(&mut reach[n], true) {
            stack.extend(&succs[n]);
        }
    }
    if !rets.iter().any(|r| reach[*r]) {
        return Err("no `ret` is reachable from the entry: the function has no return path".into());
    }
    // from which instructions a `ret` is reachable
    let mut preds: Vec<Vec<usize>> = vec![vec![]; insns.len()];
    for (n, ss) in succs.iter().enumerate() {
        for s in ss {
            preds[*s].push(n);
        }
    }
    // (U20c) a jump through a register reaches a stop only from the `auipc` just before it
    if let Some((n, _, _)) = stop_calls
        .iter()
        .find(|(n, _, through)| *through && preds[*n].iter().any(|p| *p + 1 != *n))
    {
        return Err(format!(
            "the `jalr` at {} goes to a stop through the register its `auipc` sets, but a branch or jump also lands on it; the screen cannot tell where it goes",
            at(insns[*n].0)
        ));
    }
    let mut back = vec![false; insns.len()];
    let mut stack: Vec<usize> = rets.clone();
    stack.extend(stop_calls.iter().map(|(n, _, _)| *n));
    while let Some(n) = stack.pop() {
        if !std::mem::replace(&mut back[n], true) {
            stack.extend(&preds[n]);
        }
    }
    if let Some(n) = (0..insns.len()).find(|n| reach[*n] && !back[*n]) {
        return Err(format!(
            "the instruction at {} can be reached from the entry, but no `ret` (or call to a stop) can be reached from it (an infinite loop or a dead end): the function may never return",
            at(insns[n].0)
        ));
    }
    // gp is never written (item 7)
    if let Some((k, _)) = insns
        .iter()
        .enumerate()
        .find(|(n, (_, d))| reach[*n] && effect(&d.instr).writes_gp())
        .map(|(_, x)| x)
    {
        return Err(format!(
            "the instruction at {} writes gp; gp is never written (interrupt handlers address global variables from it), in an assumed callee as in a checked function",
            at(*k)
        ));
    }
    // the accesses at a constant address: the peripheral window (item 5), the signature's global
    // variables (item 8)
    let gp = sig
        .ins
        .iter()
        .find(|(r, _)| r.0 == GP)
        .and_then(|(_, e)| e.as_const())
        .map_or(Val::Gp(0), |c| Val::K(c.rem_euclid(1 << 32) as u32));
    let globals = globals_of(sig);
    let known = consts(entry, gp, &insns, &succs);
    let mut reads = Vec::new();
    for (n, (k, d)) in insns.iter().enumerate() {
        let Some(regs) = &known[n] else { continue };
        let (base, off, w, store) = match effect(&d.instr) {
            Effect::Load(op, _, rs1, off) => (rs1, off, op.width(), false),
            Effect::Store(op, rs1, _, off) => (rs1, off, op.width(), true),
            _ => continue,
        };
        let what = || {
            format!(
                "the {w}-byte {} at {}",
                if store { "store" } else { "load" },
                at(*k)
            )
        };
        let verb = if store { "writes" } else { "reads" };
        let c = match regs[usize::from(base)] {
            None => continue,
            Some(Val::Gp(_)) => {
                return Err(format!(
                    "{} addresses memory from gp, but the signature has no `in gp: int(N)` (in ESP-IDF, `in gp: int(__global_pointer$)`): the contract is about every value of gp, and for some of them the address is outside every range the signature names, so the contract could not hold",
                    what()
                ));
            }
            Some(Val::K(c)) => c,
        };
        let a = i128::from(c.wrapping_add(off as u32));
        if let Some(why) = io_refusal(a, w, store) {
            return Err(format!(
                "{} {verb} {a:#010x}, in the peripheral window, but {why}: the model has no step for it, so the contract could not hold",
                what()
            ));
        }
        if (a + i128::from(w) <= IO_LO || IO_HI <= a)
            && let Some(why) = global_refusal(&globals, a, w, store)
        {
            return Err(format!(
                "{} {verb} {a:#010x}, but {why}, so the contract could not hold",
                what()
            ));
        }
        if !store {
            reads.push((n, a));
        }
    }
    // a loop is a backward branch or jump (every other edge goes forward) from `n` to `t`; a read
    // between the two is taken to be in the loop. (U23c) A `partial` contract does not say that the
    // callee returns, so a loop that waits on a read does not make it false
    for (n, ss) in succs
        .iter()
        .enumerate()
        .filter(|(n, _)| reach[*n] && !sig.partial)
    {
        for &t in ss.iter().filter(|t| **t <= n) {
            if let Some(m) = (t..=n)
                .find(|m| matches!(insns[*m].1.instr, Instr::Csr(op, rd, _, _) if op.reads(rd)))
            {
                return Err(format!(
                    "the CSR instruction at {} reads a CSR inside the loop that the branch or jump at {} closes: every CSR read is an arbitrary word in the model, so a loop that waits on one may never end and the contract (which says the callee returns) could not hold",
                    at(insns[m].0),
                    at(insns[n].0)
                ));
            }
            if let Some((m, a)) = reads.iter().find(|(m, _)| t <= *m && *m <= n) {
                let place = if (IO_LO..IO_HI).contains(a) {
                    "the peripheral window"
                } else {
                    "a global variable"
                };
                return Err(format!(
                    "the load at {} reads {place} ({a:#010x}) inside the loop that the branch or jump at {} closes: every read of the window or of a global variable is an arbitrary word in the model, so a loop that waits on one may never end and the contract (which says the callee returns) could not hold",
                    at(insns[*m].0),
                    at(insns[n].0)
                ));
            }
        }
    }
    let mut stops: Vec<(u32, String)> = stop_calls
        .into_iter()
        .filter(|(n, _, _)| reach[*n])
        .map(|(_, st, _)| st)
        .collect();
    stops.sort();
    stops.dedup();
    Ok(stops)
}

/// Why the model has no step for an access of `w` bytes at `a` that touches the window, or `None`
/// if it has one or the access misses the window (`InstrOk`: a load is a 4-aligned word of the
/// window, a store also apart from every block of `ioDeny`; `exec` refuses a misaligned access).
fn io_refusal(a: i128, w: u32, store: bool) -> Option<String> {
    let w = i128::from(w);
    if a + w <= IO_LO || IO_HI <= a {
        return None;
    }
    if w != 4 {
        return Some(format!(
            "only a 4-byte `{}` may {} the window",
            if store { "sw" } else { "lw" },
            if store { "write" } else { "read" }
        ));
    }
    if a < IO_LO || IO_HI < a + 4 {
        return Some("the word is not inside the window".into());
    }
    if a % 4 != 0 {
        return Some("the address is not a multiple of 4".into());
    }
    if store && let Some((name, b, n)) = check::io_deny().find(|(_, b, n)| a < b + n && *b < a + 4)
    {
        return Some(format!(
            "{name} [{b:#x}, {:#x}) is a block no store may write (ioDeny)",
            b + n
        ));
    }
    None
}

/// The byte ranges `[base, base + len)` of the signature's global variables (its borrows whose base
/// and length are numbers, [`witness::const_range`](super::witness::const_range)) and whether each
/// is read-write.
fn globals_of(sig: &Sig) -> Vec<(i128, i128, bool)> {
    sig.borrow
        .iter()
        .filter(|b| super::witness::const_range(b))
        .filter_map(|b| match &b.kind {
            CapKind::Bytes {
                base, len, mode, ..
            } => Some((base.konst, base.konst + len.konst, *mode == Mode::Rw)),
            _ => None,
        })
        .collect()
}

/// Why an access of `w` bytes at `a`, outside the window, is one the contract cannot allow (item 8),
/// or `None`: every byte lies in a global variable of the signature (a read-write one for a store)
/// and the address is aligned to the width.
fn global_refusal(globals: &[(i128, i128, bool)], a: i128, w: u32, store: bool) -> Option<String> {
    let w = i128::from(w);
    if let Some(x) = (a..a + w).find(|x| {
        !globals
            .iter()
            .any(|(lo, hi, rw)| (*rw || !store) && lo <= x && x < hi)
    }) {
        let ro = store && globals.iter().any(|(lo, hi, _)| *lo <= x && x < *hi);
        return Some(if ro {
            format!(
                "the byte at {x:#010x} is in a read-only global variable of the signature (a store needs `global SYM rw`)"
            )
        } else {
            format!(
                "the byte at {x:#010x} is in no global variable of the signature (`global SYM ro|rw`, or a borrow whose base and length are numbers)"
            )
        });
    }
    (a % w != 0).then(|| {
        format!("the address is not a multiple of {w} (a misaligned access gets the run stuck)")
    })
}

/// What the screen knows of a register: a constant, or (when the signature does not say gp's value)
/// the entry gp plus a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
    K(u32),
    Gp(u32),
}

impl Val {
    fn add(self, x: Val) -> Option<Val> {
        match (self, x) {
            (Val::K(a), Val::K(b)) => Some(Val::K(a.wrapping_add(b))),
            (Val::K(a), Val::Gp(b)) | (Val::Gp(b), Val::K(a)) => Some(Val::Gp(a.wrapping_add(b))),
            (Val::Gp(_), Val::Gp(_)) => None,
        }
    }
}

/// The registers that hold a known value before each instruction (indices into `insns`), for the
/// instructions reachable from the entry (`None` for the others): x0 is 0 and gp is `gp` at the
/// entry (item 7 keeps it); `lui`, `auipc`, and `addi` or `add` of known values make one, any other
/// write forgets it, and where paths meet only the values they agree on are kept.
fn consts(
    entry: u32,
    gp: Val,
    insns: &[(usize, nocompiler_rv::rv32::Decoded)],
    succs: &[Vec<usize>],
) -> Vec<Option<[Option<Val>; 32]>> {
    let mut zero = [None; 32];
    zero[0] = Some(Val::K(0));
    zero[usize::from(GP)] = Some(gp);
    let mut state: Vec<Option<[Option<Val>; 32]>> = vec![None; insns.len()];
    state[0] = Some(zero);
    let mut changed = true;
    while changed {
        changed = false;
        for (n, (k, d)) in insns.iter().enumerate() {
            let Some(mut r) = state[n] else { continue };
            let get = |r: &[Option<Val>; 32], x: u8| r[usize::from(x)];
            let (rd, v) = match effect(&d.instr) {
                Effect::Write(rd, Form::Const(c)) => (rd, Some(Val::K(c))),
                Effect::Write(rd, Form::Addi(rs, imm)) => {
                    (rd, get(&r, rs).and_then(|c| c.add(Val::K(imm as u32))))
                }
                Effect::Write(rd, Form::Add(a, b)) => {
                    (rd, get(&r, a).zip(get(&r, b)).and_then(|(x, y)| x.add(y)))
                }
                Effect::Write(rd, _) | Effect::Load(_, rd, _, _) => (rd, None),
                Effect::Auipc(rd, imm) => (
                    rd,
                    Some(Val::K(
                        entry.wrapping_add(2 * *k as u32).wrapping_add(imm << 12),
                    )),
                ),
                _ => (0, None),
            };
            if rd != 0 {
                r[usize::from(rd)] = v;
            }
            for &s in &succs[n] {
                let next = match state[s] {
                    None => r,
                    Some(old) => std::array::from_fn(|i| old[i].filter(|_| old[i] == r[i])),
                };
                if state[s] != Some(next) {
                    state[s] = Some(next);
                    changed = true;
                }
            }
        }
    }
    state
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(halves: &[u16]) -> Code {
        Code {
            base: 0x4080_0000,
            halves: halves.to_vec(),
        }
    }

    /// The signature of the header lines `lines` (after `#: fn f []`, before `#: stack 0`).
    fn sig(lines: &str) -> Sig {
        let text = format!("#: fn f []\n{lines}#:   stack 0\n");
        let a = super::super::ann::parse(&text, "f").unwrap();
        super::super::infer::signature("f", &a).unwrap()
    }

    /// The screen with a signature that names no global variable and says nothing of gp.
    fn screen_bare(c: &Code) -> Result<(), String> {
        screen_sig(c, &sig(""))
    }

    /// The screen with no stop.
    fn screen_sig(c: &Code, s: &Sig) -> Result<(), String> {
        screen(c, s, &[]).map(|_| ())
    }

    const RET: u16 = 0x8082;
    const LI_A0_1: u16 = 0x4505;
    const BEQZ_A0_4: u16 = 0xc111;
    const J_SELF: u16 = 0xa001;

    #[test]
    fn a_leaf_with_a_return_on_every_path_passes() {
        assert_eq!(screen_bare(&code(&[LI_A0_1, RET])), Ok(()));
        // a branch over one instruction, both ways reach the `ret`
        assert_eq!(screen_bare(&code(&[BEQZ_A0_4, LI_A0_1, RET])), Ok(()));
    }

    // lui a5, 0x60096 (PCR); lui a5, 0x600c2 (BUS_MONITOR, a block of ioDeny)
    const LUI_PCR: [u16; 2] = [0x67b7, 0x6009];
    const LUI_BUS_MONITOR: [u16; 2] = [0x27b7, 0x600c];
    // c.lw a0, 0(a5); c.lw a4, 0(a5); c.beqz a4, -2
    const C_LW_A0: u16 = 0x4388;
    const C_LW_A4: u16 = 0x4398;
    const BEQZ_A4_BACK: u16 = 0xdf7d;

    #[test]
    fn a_word_read_of_the_window_passes_and_a_stuck_access_is_refused() {
        // a word of PCR, or of BUS_MONITOR (a block of ioDeny only limits stores): the model reads it
        let pcr = [&LUI_PCR[..], &[C_LW_A0, RET]].concat();
        assert_eq!(screen_bare(&code(&pcr)), Ok(()));
        let bus = [&LUI_BUS_MONITOR[..], &[C_LW_A0, RET]].concat();
        assert_eq!(screen_bare(&code(&bus)), Ok(()));
        // a constant outside the window is no peripheral (strcmp's mask: lui a5, 0x7f7f8)
        assert_eq!(screen_bare(&code(&[0x87b7, 0x7f7f, RET])), Ok(()));
        // esp_cache_err_clear_active_err: lui a5, 0x600c8; addi a5, a5, 0; li a4, 31;
        // sw a4, 364(a5) (CACHE's L1_CACHE_ACS_FAIL_INT_CLR, a word unit U21a opened)
        let clr = [0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa623, 0x16e7, RET];
        assert_eq!(screen_bare(&code(&clr)), Ok(()));
        // the same with sw a4, 4(a5): CACHE's L1_CACHE_CTRL, denied
        let e = screen_bare(&code(&[
            0x87b7, 0x600c, 0x8793, 0x0007, 0x477d, 0xa223, 0x00e7, RET,
        ]))
        .unwrap_err();
        assert!(
            e.contains("store at 0x4080000a (+0xa) writes 0x600c8004")
                && e.contains("CACHE [0x600c8000, 0x600c816c)"),
            "{e}"
        );
        // lui a5, 0x60004 (I2C); sw zero, -2048(a5): the address is in MSPI1, a denied block
        let e = screen_bare(&code(&[0x47b7, 0x6000, 0xa023, 0x8007, RET])).unwrap_err();
        assert!(e.contains("0x60003800") && e.contains("MSPI1"), "{e}");
        // lbu a0, 0(a5): a byte of the window
        let e = screen_bare(&code(&[&LUI_PCR[..], &[0xc503, 0x0007, RET]].concat())).unwrap_err();
        assert!(
            e.contains("1-byte load") && e.contains("only a 4-byte `lw`"),
            "{e}"
        );
    }

    #[test]
    fn a_loop_that_reads_the_window_is_refused() {
        // lui a5, 0x60096; L: c.lw a4, 0(a5); c.beqz a4, L; ret: polls a status word
        let poll = [&LUI_PCR[..], &[C_LW_A4, BEQZ_A4_BACK, RET]].concat();
        let e = screen_bare(&code(&poll)).unwrap_err();
        assert!(
            e.contains("may never end") && e.contains("0x60096000"),
            "{e}"
        );
        // a word read once before a loop: lui a5, 0x60096; c.lw a4, 0(a5); L: c.beqz a4, L; ret
        // (the screen does not follow the value)
        let once = [&LUI_PCR[..], &[C_LW_A4, 0xc301, RET]].concat();
        assert_eq!(screen_bare(&code(&once)), Ok(()));
        // the same loop on a register that is not a known constant reads no window the screen sees
        let ram = [LI_A0_1, C_LW_A4, BEQZ_A4_BACK, RET];
        assert_eq!(screen_bare(&code(&ram)), Ok(()));
    }

    #[test]
    fn a_partial_signature_lets_a_loop_wait_on_the_window_or_a_csr() {
        // (unit U23c) the polling loop of `a_loop_that_reads_the_window_is_refused`, with a `partial`
        // signature: its hypothesis `MeetsP` does not say that the callee returns
        let partial = |body: &str| {
            let text = format!("#: partial fn f []\n{body}#:   stack 0\n");
            let a = super::super::ann::parse(&text, "f").unwrap();
            super::super::infer::signature("f", &a).unwrap()
        };
        let poll = [&LUI_PCR[..], &[C_LW_A4, BEQZ_A4_BACK, RET]].concat();
        assert_eq!(screen_sig(&code(&poll), &partial("")), Ok(()));
        // ets_delay_us's wait: csrr a4, mcycle; L: csrr a5, mcycle; sub a5, a5, a4; bltu a5, a0, L;
        // ret. Refused with a total signature, passed with a `partial` one
        let delay = [0x2773, 0xb000, 0x27f3, 0xb000, 0x8f99, 0xede3, 0xfea7, RET];
        let e = screen_bare(&code(&delay)).unwrap_err();
        assert!(e.contains("reads a CSR inside the loop"), "{e}");
        assert_eq!(screen_sig(&code(&delay), &partial("")), Ok(()));
        // item 4 still holds: `j .` after the read has no way out, `partial` or not
        let stuck = [&LUI_PCR[..], &[C_LW_A4, J_SELF]].concat();
        let e = screen_sig(&code(&stuck), &partial("")).unwrap_err();
        assert!(e.contains("no return path"), "{e}");
    }

    // vTaskSuspendAll: lui a4, 0x40809; c.lw a5, 0(a4); c.addi a5, 1; c.sw a5, 0(a4); ret
    const SUSPEND: [u16; 6] = [0x9737, 0x4080, 0x431c, 0x0785, 0xc31c, RET];
    // uxSchedulerSuspended, 0x40809000, 4 bytes
    const SUSPENDED_RW: &str = "#:   borrow 1082167296 ↦ bytes[4] rw\n";

    #[test]
    fn an_access_at_a_constant_address_needs_a_global_of_the_signature() {
        let c = code(&SUSPEND);
        assert_eq!(screen_sig(&c, &sig(SUSPENDED_RW)), Ok(()));
        // no global variable: the load at 0x40809000 is outside every range of the contract
        let e = screen_bare(&c).unwrap_err();
        assert!(
            e.contains("4-byte load at 0x40800004 (+0x4) reads 0x40809000")
                && e.contains("in no global variable of the signature"),
            "{e}"
        );
        // read-only: the store is refused
        let e = screen_sig(&c, &sig("#:   borrow 1082167296 ↦ bytes[4] ro\n")).unwrap_err();
        assert!(
            e.contains("store at 0x40800008 (+0x8)") && e.contains("read-only global variable"),
            "{e}"
        );
        // a global elsewhere (xTickCount) does not hold it
        let e = screen_sig(&c, &sig("#:   borrow 1082167332 ↦ bytes[4] rw\n")).unwrap_err();
        assert!(e.contains("in no global variable"), "{e}");
        // two bytes of the word in one global and two in the next: every byte is held
        let split = "#:   borrow 1082167296 ↦ bytes[2] rw\n#:   borrow 1082167298 ↦ bytes[2] rw\n";
        assert_eq!(screen_sig(&c, &sig(split)), Ok(()));
        // lui a4, 0x40809; lw a5, 2(a4); ret: inside an 8-byte global, but not 4-aligned
        let e = screen_sig(
            &code(&[0x9737, 0x4080, 0x2783, 0x0027, RET]),
            &sig("#:   borrow 1082167296 ↦ bytes[8] ro\n"),
        )
        .unwrap_err();
        assert!(e.contains("not a multiple of 4"), "{e}");
    }

    // lui a5, 0x40809; L: c.lw a4, 0(a5); c.beqz a4, L; ret: waits for a global flag
    const LUI_A5_GLOBAL: [u16; 2] = [0x97b7, 0x4080];

    #[test]
    fn a_loop_that_reads_a_global_is_refused() {
        let poll = [&LUI_A5_GLOBAL[..], &[C_LW_A4, BEQZ_A4_BACK, RET]].concat();
        let e = screen_sig(&code(&poll), &sig(SUSPENDED_RW)).unwrap_err();
        assert!(
            e.contains("reads a global variable (0x40809000)") && e.contains("may never end"),
            "{e}"
        );
    }

    // modem_clock_device_context: addi a0, gp, -580; lhu a5, 14(a0); ret
    const DEV_FROM_GP: [u16; 5] = [0x8513, 0xdbc1, 0x5783, 0x00e5, RET];
    // dev.1, 0x408078c0, 60 bytes
    const DEV_RW: &str = "#:   borrow 1082161344 ↦ bytes[60] rw\n";
    // __global_pointer$ of the fixture, 0x40807b04
    const IN_GP: &str = "#:   in gp: int(1082161924)\n";

    #[test]
    fn gp_is_the_constant_of_the_in_clause() {
        let c = code(&DEV_FROM_GP);
        assert_eq!(screen_sig(&c, &sig(&format!("{IN_GP}{DEV_RW}"))), Ok(()));
        // gp of another value: the half-word is outside dev.1
        let e =
            screen_sig(&c, &sig(&format!("#:   in gp: int(1082162924)\n{DEV_RW}"))).unwrap_err();
        assert!(e.contains("in no global variable"), "{e}");
        // no `in gp`: gp is any word
        let e = screen_sig(&c, &sig(DEV_RW)).unwrap_err();
        assert!(
            e.contains("addresses memory from gp") && e.contains("in gp"),
            "{e}"
        );
        // modem_clock_domain_icg_config: addi a0, gp, -592; ret: gp is read, no memory is touched
        assert_eq!(screen_bare(&code(&[0x8513, 0xdb01, RET])), Ok(()));
    }

    #[test]
    fn a_write_to_gp_is_refused() {
        // c.addi gp, 4; c.addi gp, -4; ret: gp is put back, still refused
        let e = screen_bare(&code(&[0x0191, 0x11f1, RET])).unwrap_err();
        assert!(
            e.contains("instruction at 0x40800000 (+0x0) writes gp"),
            "{e}"
        );
        // past a `ret` nothing is reachable: ret; c.addi gp, 4; ret
        assert_eq!(screen_bare(&code(&[RET, 0x0191, RET])), Ok(()));
    }

    #[test]
    fn no_return_path_is_refused() {
        let e = screen_bare(&code(&[J_SELF])).unwrap_err();
        assert!(e.contains("no `ret`"), "{e}");
        // a branch whose fall-through is a loop with no exit
        let e = screen_bare(&code(&[BEQZ_A0_4, J_SELF, RET])).unwrap_err();
        assert!(e.contains("may never return"), "{e}");
    }

    /// A stop at 0x40800100 (unit U20c).
    fn stop() -> Vec<(u32, String)> {
        vec![(0x4080_0100, "__assert_func".to_string())]
    }

    #[test]
    fn a_call_or_a_jump_to_a_stop_ends_the_path() {
        // c.beqz a0, +4; c.jal 0x40800100 (at +2); ret
        let c = code(&[BEQZ_A0_4, 0x28fd, RET]);
        assert_eq!(screen(&c, &sig(""), &stop()), Ok(stop()));
        // without the stop it is a call
        assert!(screen_bare(&c).unwrap_err().contains("it is a call"));
        // c.beqz a0, +4; c.j 0x40800100 (at +2, jal x0); ret
        let c = code(&[BEQZ_A0_4, 0xa8fd, RET]);
        assert_eq!(screen(&c, &sig(""), &stop()), Ok(stop()));
        // c.beqz a0, +10; auipc ra, 0; jalr ra, 254(ra) (from +2: 0x40800100); ret
        let c = code(&[0xc509, 0x0097, 0x0000, 0x80e7, 0x0fe0, RET]);
        assert_eq!(screen(&c, &sig(""), &stop()), Ok(stop()));
        // auipc t1, 0; jr 254(t1): a jump to the stop
        let c = code(&[0xc509, 0x0317, 0x0000, 0x0067, 0x0fe3, RET]);
        assert_eq!(screen(&c, &sig(""), &stop()), Ok(stop()));
        // auipc t1, 0; jr 240(t1) misses the stop (0x408000f2): a jump through a register
        let c = code(&[0xc509, 0x0317, 0x0000, 0x0067, 0x0f03, RET]);
        assert!(
            screen(&c, &sig(""), &stop())
                .unwrap_err()
                .contains("through a register")
        );
        // a stop on no path from the entry is not listed: ret; c.jal 0x40800100 (at +2)
        assert_eq!(screen(&code(&[RET, 0x28fd]), &sig(""), &stop()), Ok(vec![]));
        // every path ends at a stop: no `ret` is reachable, refused as before
        let abort = vec![(0x4080_00fc, "abort".to_string())];
        let e = screen(&code(&[0x28f5, RET]), &sig(""), &abort).unwrap_err();
        assert!(e.contains("no `ret` is reachable"), "{e}");
    }

    #[test]
    fn a_call_or_a_jump_out_or_running_off_the_end_is_refused() {
        // jal ra, 0 (a call to itself); ret
        let e = screen_bare(&code(&[0x00ef, 0x0000, RET])).unwrap_err();
        assert!(e.contains("it is a call"), "{e}");
        // c.j +8, out of a 2-parcel symbol
        let e = screen_bare(&code(&[0xa021, RET])).unwrap_err();
        assert!(e.contains("outside the symbol"), "{e}");
        let e = screen_bare(&code(&[LI_A0_1])).unwrap_err();
        assert!(e.contains("runs off the end"), "{e}");
        // jalr x0, 0(a5): a jump through a register
        let e = screen_bare(&code(&[0x8782, RET])).unwrap_err();
        assert!(e.contains("through a register"), "{e}");
    }

    // csrr a0, mstatus; csrr a0, 0x345 (mnxti); csrrw a5, 0x347, a5 (mintthresh); csrw mtvec, a0
    const CSRR_MSTATUS: [u16; 2] = [0x2573, 0x3000];
    const CSRR_MNXTI: [u16; 2] = [0x2573, 0x3450];
    const CSRRW_MINTTHRESH: [u16; 2] = [0x97f3, 0x3477];
    const CSRW_MTVEC: [u16; 2] = [0x1073, 0x3055];

    #[test]
    fn a_csr_instruction_passes_only_within_the_tables() {
        // (unit U19b) a read of a CSR of csrRead
        assert_eq!(
            screen_bare(&code(&[&CSRR_MSTATUS[..], &[RET]].concat())),
            Ok(())
        );
        let e = screen_bare(&code(&[&CSRR_MNXTI[..], &[RET]].concat())).unwrap_err();
        assert!(
            e.contains("reads CSR 0x345, which is not in csrRead"),
            "{e}"
        );
        let e = screen_bare(&code(&[&CSRW_MTVEC[..], &[RET]].concat())).unwrap_err();
        assert!(e.contains("writes CSR 0x305"), "{e}");
        // (unit U19c) a write of mintthresh, raised or lowered
        assert_eq!(
            screen_bare(&code(&[&CSRRW_MINTTHRESH[..], &[RET]].concat())),
            Ok(())
        );
    }

    #[test]
    fn a_loop_that_reads_a_csr_is_refused() {
        // L: rdcycle a4; c.beqz a4, L; ret: waits on the counter
        let e = screen_bare(&code(&[0x2773, 0xc000, 0xdf75, RET])).unwrap_err();
        assert!(
            e.contains("CSR instruction at 0x40800000 (+0x0)") && e.contains("may never end"),
            "{e}"
        );
        // read once before the loop: rdcycle a4; L: c.beqz a4, L; ret
        assert_eq!(screen_bare(&code(&[0x2773, 0xc000, 0xc301, RET])), Ok(()));
    }

    #[test]
    fn undecodable_bytes_are_refused() {
        let e = screen_bare(&code(&[0x0000, RET])).unwrap_err();
        assert!(e.contains("do not decode"), "{e}");
    }
}
