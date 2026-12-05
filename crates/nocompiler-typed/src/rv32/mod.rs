//! The RV32 (ESP32-C61, RV32IMC, ILP32) safety checker for the functions of an ELF32 image: one
//! function, or a closed set of functions that call each other (U9b, [`check_set`]).
//!
//! The instructions are read straight from the ELF (`nocompiler_rv::rv32_elf::function`, the
//! same parcels the Lean `NoCompiler.RV32.Code` holds); the annotations are a per-function
//! `.ann` file in the format of `safe annotate` (`ann.rs`); the checker (`check.rs`) is the Rust
//! twin of `lean/NoCompiler/RV32/Check.lean`; `infer.rs` makes the record the checker decides;
//! `lean.rs` writes that record as a Lean module, which the Lean checker decides again
//! (`tests/rv32_lean.rs`) and, when accepted, turns into `Meets` with `Fn.check_sound`.
//!
//! A callee whose contract is assumed instead of proved (U9c, [`check_set_assuming`], [`assume`])
//! has its bytes in the image and its signature from its `.ann`; the result is then `proved_assuming`.
//!
//! `checked` here means this crate's checker accepts; it is not a proof. The proof is the Lean
//! module (`--export-lean`), and `safe prove` for riscv32 (`nocompiler-rel`'s `kernel/rv32.rs`)
//! has the kernel check it and audits the axioms; only that is `proved`.

pub mod ann;
pub mod assume;
pub mod check;
pub mod cli;
pub mod infer;
pub mod lean;
pub mod witness;

use nocompiler_rv::rv32_elf::{Code, Image};
use std::collections::{BTreeMap, BTreeSet};

/// The result of checking a function.
pub struct Checked {
    pub code: Code,
    /// The record that was decided (its `queries` count the entailments asked).
    pub record: check::Fn,
    pub outcome: check::Outcome,
    /// The data objects the `.ann`'s `global` lines named (`ann::Ann::globals`), for the report.
    pub global_names: Vec<(String, u32, u32)>,
}

impl Checked {
    /// The blocks of the peripheral window the function reads and writes, if it is accepted
    /// (none otherwise): a report for the output, not part of the verdict ([`check::Fn::io_blocks`]).
    pub fn io_blocks(&self) -> check::IoBlocks {
        if self.outcome.accepted() {
            self.record.io_blocks(&self.code)
        } else {
            check::IoBlocks::default()
        }
    }

    /// The global variables the function reads and writes, if it is accepted (none otherwise): a
    /// report for the output, not part of the verdict ([`check::Fn::globals`]).
    pub fn globals(&self) -> check::Globals {
        if self.outcome.accepted() {
            self.record.globals(&self.code, &self.global_names)
        } else {
            check::Globals::default()
        }
    }
}

/// Why no verdict was reached: the input is not usable (bad ELF, no such function, a `.ann` that
/// does not make a record). The rejections are in the `Checked` of the `Ok` case.
#[derive(Debug)]
pub enum Failure {
    /// The ELF or the function cannot be read as RV32 code.
    Elf(String),
    /// The `.ann` file does not parse.
    Ann(ann::AnnError),
    /// The functions named together are not a closed set a proof can be about (a name twice,
    /// segments that overlap, functions that call each other in a cycle).
    Set(String),
    /// An assumed callee (U9c) that cannot be assumed: no bytes in the image, the screen of
    /// [`assume`] refuses it, or nothing in the set calls it.
    Assume { name: String, msg: String },
    /// The `.ann` file parses but no record can be made from it.
    Record {
        /// The function's address, for the offsets in the rejections.
        entry: u32,
        rejects: Vec<check::Reject>,
    },
}

/// Check the function `name` of the ELF32 image `elf` against the `.ann` text. A call is refused:
/// the function is the whole set (see [`check_set`]).
pub fn check_function(elf: &[u8], name: &str, ann_text: &str) -> Result<Checked, Failure> {
    let mut set = check_set(elf, &[(name, ann_text)]).map_err(|(_, f)| f)?;
    Ok(set.members.remove(0))
}

/// A closed set of functions checked together (U9b): every callee of a function is one of the
/// set, and each is checked on its own bytes with the signatures of its callees in its table.
pub struct SetChecked {
    /// The image: the segments of the members, in the order of `members`.
    pub image: Image,
    /// The members, callers first: the order of the Lean `Prog` (a function's callees all come
    /// after it, `Prog.ok`).
    pub members: Vec<Checked>,
    /// The callees whose contracts are assumed (U9c), in the order given. Their segments follow
    /// the members' in `image`.
    pub assumed: Vec<Assumed>,
}

/// A callee whose contract is assumed, not proved (unit U9c): its bytes are a segment of the
/// image, its signature is the one in its `.ann`, and nothing checks that the bytes meet it.
pub struct Assumed {
    pub name: String,
    pub code: Code,
    pub sig: crate::sig::Sig,
    /// The signature as the `.ann` header wrote it, on one line, for the output.
    pub sig_text: String,
}

impl Assumed {
    /// `SYM@0xADDR: fn SYM [..] in .. out ..`, as the output lists an assumption.
    pub fn show(&self) -> String {
        format!("{}@{:#010x}: {}", self.name, self.code.base, self.sig_text)
    }

    pub fn dom(&self) -> check::Dom {
        assume::dom(&self.code)
    }
}

/// A failure of one function of a set (named), or of the set (the name is empty).
pub type SetError = (String, Failure);

/// The addresses a function's calls and tail calls go to, found by reading the instructions in
/// order: `jal ra` and `c.jal` go to their own target, and so do `jal x0` and `c.j` when it is
/// outside the function (a tail call, U12); `jalr ra, off(rs)` and `jalr x0, off(rs)` (other than
/// the return) go to `auipc`'s constant plus `off` when `rs` was made by an `auipc` that nothing has
/// written over since. This only picks the
/// callees the function's table gets; the checker decides each call on the types, so a call
/// this misses is refused there, and one it invents costs a table entry that nothing uses.
pub fn call_targets(code: &Code) -> BTreeSet<u32> {
    use check::{Effect, effect, fetch};
    use nocompiler_rv::rv32::Instr;
    let mut out = BTreeSet::new();
    let mut consts: BTreeMap<u8, u32> = BTreeMap::new();
    let mut k = 0;
    while k < code.halves.len() {
        let Some(d) = fetch(code, k) else { break };
        let pc = code.base.wrapping_add(2 * k as u32);
        match (effect(&d.instr), d.instr) {
            (Effect::Auipc(rd, imm), _) => {
                consts.insert(rd, pc.wrapping_add(imm << 12));
            }
            (Effect::Call, Instr::Jal(_, off)) => {
                out.insert(pc.wrapping_add(off.signed() as u32));
                consts.retain(|r, _| check::KEPT[1..].contains(r));
            }
            (Effect::Call, Instr::Jalr(_, rs1, off)) => {
                if let Some(c) = consts.get(&rs1.0) {
                    out.insert(c.wrapping_add(off.signed() as u32) & !1);
                }
                consts.retain(|r, _| check::KEPT[1..].contains(r));
            }
            (Effect::Jump(off), _) => {
                let t = pc.wrapping_add(off as u32);
                if t.wrapping_sub(code.base) >= 2 * code.halves.len() as u32 {
                    out.insert(t);
                }
            }
            (Effect::Reject, Instr::Jalr(rd, rs1, off)) if rd.0 == 0 => {
                if let Some(c) = consts.get(&rs1.0) {
                    out.insert(c.wrapping_add(off.signed() as u32) & !1);
                }
            }
            (Effect::Write(rd, _) | Effect::Load(_, rd, _, _), _) => {
                consts.remove(&rd);
            }
            _ => {}
        }
        k += usize::from(d.len) / 2;
    }
    out
}

/// The functions in an order where every callee comes before its callers (`edges[i]` are the
/// callees of `i`), or the calls of a cycle (the first function again at the end).
pub fn callee_first_order(edges: &[Vec<usize>]) -> Result<Vec<usize>, Vec<usize>> {
    fn visit(
        i: usize,
        edges: &[Vec<usize>],
        state: &mut [u8],
        order: &mut Vec<usize>,
        path: &mut Vec<usize>,
    ) -> Result<(), Vec<usize>> {
        state[i] = 1;
        path.push(i);
        for &j in &edges[i] {
            match state[j] {
                1 => {
                    let at = path.iter().position(|p| *p == j).unwrap_or(0);
                    let mut cyc = path[at..].to_vec();
                    cyc.push(j);
                    return Err(cyc);
                }
                0 => visit(j, edges, state, order, path)?,
                _ => {}
            }
        }
        path.pop();
        state[i] = 2;
        order.push(i);
        Ok(())
    }
    let mut order = Vec::new();
    let mut state = vec![0u8; edges.len()]; // 0 new, 1 on the path, 2 done
    for i in 0..edges.len() {
        if state[i] == 0 {
            visit(i, edges, &mut state, &mut order, &mut Vec::new())?;
        }
    }
    Ok(order)
}

/// Check the functions `fns` (name and `.ann` text) of the ELF32 image `elf` as one closed set.
///
/// Each function's table holds the functions of the set that it calls, found by
/// [`call_targets`]; they are checked callees first (a callee's signature and full region are in
/// its callers' tables), and the result lists them callers first. A cycle among the calls, a name
/// twice, or overlapping segments is [`Failure::Set`].
pub fn check_set(elf: &[u8], fns: &[(&str, &str)]) -> Result<SetChecked, SetError> {
    check_set_assuming(elf, fns, &[])
}

/// [`check_set`] with callees whose contracts are assumed (`assumed`: name and `.ann` text; only
/// the signature of the `.ann` is read). Each is screened ([`assume::screen`]) and must be called
/// by some function of the set; its bytes join the image, and a call to it is checked like a call
/// to a proved function, with the signature of its `.ann` and its own bytes as the region.
pub fn check_set_assuming(
    elf: &[u8],
    fns: &[(&str, &str)],
    assumed: &[(&str, &str)],
) -> Result<SetChecked, SetError> {
    let set = |m: String| (String::new(), Failure::Set(m));
    let mut names: BTreeSet<&str> = BTreeSet::new();
    for (n, _) in fns {
        if !names.insert(n) {
            return Err(set(format!("`{n}` is named twice")));
        }
    }
    let mut codes: Vec<Code> = Vec::new();
    for (n, _) in fns {
        let c = nocompiler_rv::rv32_elf::function(elf, n)
            .map_err(|e| (n.to_string(), Failure::Elf(e)))?;
        codes.push(c);
    }
    // the assumed callees: their bytes, the screen, and the signature of the `.ann`
    let mut acodes: Vec<Code> = Vec::new();
    let mut asigs: Vec<(crate::sig::Sig, String)> = Vec::new();
    for (n, text) in assumed {
        if !names.insert(n) {
            return Err((
                n.to_string(),
                Failure::Assume {
                    name: n.to_string(),
                    msg: "it is also named as a function of the set, or assumed twice; a callee is proved or assumed, not both".into(),
                },
            ));
        }
        let refuse = |msg: String| {
            (
                n.to_string(),
                Failure::Assume {
                    name: n.to_string(),
                    msg,
                },
            )
        };
        let c = nocompiler_rv::rv32_elf::function(elf, n).map_err(|e| {
            refuse(format!(
                "its bytes cannot be read from the image ({e}); an assumed callee needs its own bytes in the ELF, which a ROM function does not have"
            ))
        })?;
        let a = parse_ann(elf, text, n).map_err(|e| (n.to_string(), Failure::Ann(e)))?;
        let sig = infer::signature(n, &a).map_err(|rejects| {
            (
                n.to_string(),
                Failure::Record {
                    entry: c.base,
                    rejects,
                },
            )
        })?;
        assume::screen(&c, &sig)
            .map_err(|m| refuse(format!("{m}. What the screen checks: {}", assume::WHAT)))?;
        let sig_text = a
            .header
            .iter()
            .map(|h| h.text.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join(" ");
        acodes.push(c);
        asigs.push((sig, sig_text));
    }
    let all: Vec<(&str, &Code)> = fns
        .iter()
        .map(|(n, _)| *n)
        .chain(assumed.iter().map(|(n, _)| *n))
        .zip(codes.iter().chain(&acodes))
        .collect();
    let image = Image {
        segs: codes.iter().chain(&acodes).cloned().collect(),
    };
    if let Some((i, j)) = image.overlap() {
        return Err(set(if i == j {
            format!("`{}` wraps around the address space", all[i].0)
        } else {
            format!(
                "the code of `{}` ({:#010x}) and of `{}` ({:#010x}) overlaps; the segments of a proof's image must be apart",
                all[i].0, all[i].1.base, all[j].0, all[j].1.base
            )
        }));
    }
    let anns: Vec<ann::Ann> = fns
        .iter()
        .map(|(n, text)| parse_ann(elf, text, n).map_err(|e| (n.to_string(), Failure::Ann(e))))
        .collect::<Result<_, _>>()?;
    // the call graph on the set's functions
    let by_entry: BTreeMap<u32, usize> =
        codes.iter().enumerate().map(|(i, c)| (c.base, i)).collect();
    let edges: Vec<Vec<usize>> = codes
        .iter()
        .enumerate()
        .map(|(i, c)| {
            call_targets(c)
                .into_iter()
                .filter_map(|t| by_entry.get(&t).copied())
                .filter(|j| *j != i)
                .collect()
        })
        .collect();
    // the assumed callees each function calls (the callees of the set's functions are above)
    let a_by_entry: BTreeMap<u32, usize> = acodes
        .iter()
        .enumerate()
        .map(|(i, c)| (c.base, i))
        .collect();
    let a_edges: Vec<Vec<usize>> = codes
        .iter()
        .map(|c| {
            call_targets(c)
                .into_iter()
                .filter_map(|t| a_by_entry.get(&t).copied())
                .collect()
        })
        .collect();
    if let Some(j) = (0..acodes.len()).find(|j| !a_edges.iter().any(|e| e.contains(j))) {
        let n = assumed[j].0;
        return Err((
            n.to_string(),
            Failure::Assume {
                name: n.to_string(),
                msg: format!(
                    "no function of the set calls it ({:#010x}); an assumption that nothing uses is refused so that `proved_assuming` lists only contracts the result depends on",
                    acodes[j].base
                ),
            },
        ));
    }
    let order = callee_first_order(&edges).map_err(|cyc| {
        set(format!(
            "the functions call each other in a cycle: {}; recursion is not supported (the closed set has no cycle)",
            cyc.iter().map(|j| fns[*j].0).collect::<Vec<_>>().join(" -> ")
        ))
    })?;
    let mut symbols: Vec<(u32, String)> = fns
        .iter()
        .zip(&codes)
        .map(|((n, _), c)| (c.base, n.to_string()))
        .collect();
    symbols.extend(
        nocompiler_rv::rv32_elf::function_symbols(elf)
            .unwrap_or_default()
            .into_iter()
            .map(|(a, _, n)| (a, n)),
    );
    let mut done: BTreeMap<usize, Checked> = BTreeMap::new();
    for &i in &order {
        let (name, _) = fns[i];
        let mut callees: Vec<check::Callee> = edges[i]
            .iter()
            .map(|j| {
                let m = &done[j];
                check::Callee {
                    name: fns[*j].0.to_string(),
                    entry: m.record.entry,
                    sig: m.record.sig.clone(),
                    dom: m.record.full_dom(),
                }
            })
            .collect();
        callees.extend(a_edges[i].iter().map(|j| check::Callee {
            name: assumed[*j].0.to_string(),
            entry: acodes[*j].base,
            sig: asigs[*j].0.clone(),
            dom: assume::dom(&acodes[*j]),
        }));
        let code = codes[i].clone();
        let record = infer::build_in(&code, name, &anns[i], callees, symbols.clone()).map_err(
            |rejects| {
                (
                    name.to_string(),
                    Failure::Record {
                        entry: code.base,
                        rejects,
                    },
                )
            },
        )?;
        let outcome = record.check(&code);
        done.insert(
            i,
            Checked {
                code,
                record,
                outcome,
                global_names: anns[i].globals.clone(),
            },
        );
    }
    let members: Vec<Checked> = order
        .iter()
        .rev()
        .map(|i| done.remove(i).expect("every function was checked"))
        .collect();
    let assumed: Vec<Assumed> = assumed
        .iter()
        .zip(acodes)
        .zip(asigs)
        .map(|(((n, _), code), (sig, sig_text))| Assumed {
            name: n.to_string(),
            code,
            sig,
            sig_text,
        })
        .collect();
    let image = Image {
        segs: members
            .iter()
            .map(|m| m.code.clone())
            .chain(assumed.iter().map(|a| a.code.clone()))
            .collect(),
    };
    Ok(SetChecked {
        image,
        members,
        assumed,
    })
}

/// Read the `.ann` text of the function `sym`, with its `global SYM ro|rw` lines expanded from the
/// data objects of the ELF32 image `elf` (unit U15a, [`ann::expand_globals`]) and `__global_pointer$`
/// replaced with its address (unit U15c, [`ann::expand_gp`]).
fn parse_ann(elf: &[u8], text: &str, sym: &str) -> Result<ann::Ann, ann::AnnError> {
    let mut a = ann::parse(text, sym)?;
    ann::expand_gp(&mut a, || {
        nocompiler_rv::rv32_elf::symbol_addr(elf, ann::GP_SYM)
    })?;
    ann::expand_globals(&mut a, |name| {
        let o = nocompiler_rv::rv32_elf::object(elf, name)?;
        Ok(ann::GlobalObj {
            addr: o.addr,
            size: o.size,
            writable: o.writable,
            section: o.section,
        })
    })?;
    Ok(a)
}

/// Check the function `name` given as parcels (`Code`) against the `.ann` text: what
/// [`check_function`] does after it has read the function out of an ELF. The tests use it for
/// hand-written parcel sequences (`lean/TypedTests/RV32Frame.lean`).
pub fn check_code(code: Code, name: &str, ann_text: &str) -> Result<Checked, Failure> {
    let mut ann = ann::parse(ann_text, name).map_err(Failure::Ann)?;
    ann::expand_gp(&mut ann, || {
        Err("no ELF image to look the symbol up in; write its address as a number".into())
    })
    .map_err(Failure::Ann)?;
    ann::expand_globals(&mut ann, |_| {
        Err("no ELF image to look the symbol up in; write `borrow ADDR ↦ bytes[N] ro|rw`".into())
    })
    .map_err(Failure::Ann)?;
    let record = infer::build(&code, name, &ann).map_err(|rejects| Failure::Record {
        entry: code.base,
        rejects,
    })?;
    let outcome = record.check(&code);
    Ok(Checked {
        code,
        record,
        outcome,
        global_names: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::callee_first_order;

    #[test]
    fn callees_come_before_their_callers() {
        // 0 calls 1 and 2; 2 calls 1; 3 calls nothing
        let order = callee_first_order(&[vec![1, 2], vec![], vec![1], vec![]]).unwrap();
        let at = |i: usize| order.iter().position(|j| *j == i).unwrap();
        assert!(at(1) < at(2) && at(2) < at(0));
        assert_eq!(order.len(), 4);
    }

    #[test]
    fn a_cycle_is_named() {
        // 0 -> 1 -> 2 -> 1
        assert_eq!(
            callee_first_order(&[vec![1], vec![2], vec![1]]),
            Err(vec![1, 2, 1])
        );
        assert_eq!(callee_first_order(&[vec![1], vec![0]]), Err(vec![0, 1, 0]));
    }
}
