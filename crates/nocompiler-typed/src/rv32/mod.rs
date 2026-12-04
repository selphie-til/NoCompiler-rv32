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
//! `checked` here means this crate's checker accepts; it is not a proof. The proof is the Lean
//! module (`--export-lean`), and `safe prove` for riscv32 (`nocompiler-rel`'s `kernel/rv32.rs`)
//! has the kernel check it and audits the axioms; only that is `proved`.

pub mod ann;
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
}

/// A failure of one function of a set (named), or of the set (the name is empty).
pub type SetError = (String, Failure);

/// The addresses a function's calls go to, found by reading the instructions in order: `jal ra`
/// and `c.jal` go to their own target; `jalr ra, off(rs)` goes to `auipc`'s constant plus `off`
/// when `rs` was made by an `auipc` that nothing has written over since. This only picks the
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
    let image = Image {
        segs: codes.clone(),
    };
    if let Some((i, j)) = image.overlap() {
        return Err(set(if i == j {
            format!("`{}` wraps around the address space", fns[i].0)
        } else {
            format!(
                "the code of `{}` ({:#010x}) and of `{}` ({:#010x}) overlaps; the segments of a proof's image must be apart",
                fns[i].0, codes[i].base, fns[j].0, codes[j].base
            )
        }));
    }
    let anns: Vec<ann::Ann> = fns
        .iter()
        .map(|(n, text)| ann::parse(text, n).map_err(|e| (n.to_string(), Failure::Ann(e))))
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
        let callees: Vec<check::Callee> = edges[i]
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
            },
        );
    }
    let members: Vec<Checked> = order
        .iter()
        .rev()
        .map(|i| done.remove(i).expect("every function was checked"))
        .collect();
    let image = Image {
        segs: members.iter().map(|m| m.code.clone()).collect(),
    };
    Ok(SetChecked { image, members })
}

/// Check the function `name` given as parcels (`Code`) against the `.ann` text: what
/// [`check_function`] does after it has read the function out of an ELF. The tests use it for
/// hand-written parcel sequences (`lean/TypedTests/RV32Frame.lean`).
pub fn check_code(code: Code, name: &str, ann_text: &str) -> Result<Checked, Failure> {
    let ann = ann::parse(ann_text, name).map_err(Failure::Ann)?;
    let record = infer::build(&code, name, &ann).map_err(|rejects| Failure::Record {
        entry: code.base,
        rejects,
    })?;
    let outcome = record.check(&code);
    Ok(Checked {
        code,
        record,
        outcome,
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
