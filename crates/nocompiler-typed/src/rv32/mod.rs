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
pub mod batch_infer;
pub mod check;
pub mod cli;
pub mod infer;
pub mod lean;
mod recursive;
pub mod rom;
mod targets;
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
    /// The image: members' bodies in order, assumed callees, then any ROM frame helpers.
    pub image: Image,
    /// The members, callers first: the order of the Lean `Prog` (a function's callees all come
    /// after it, `Prog.ok`).
    pub members: Vec<Checked>,
    /// The callees whose contracts are assumed (U9c), in the order given. Their segments follow
    /// the members' in `image`.
    pub assumed: Vec<Assumed>,
    /// (unit U17a) The members that no `--function` named: the ROM jump-table entries the given
    /// functions call, each with its implementation's signature.
    pub stubs: Vec<String>,
    /// (unit U17a) The `--rom` image's path, when some segment of `image` is its bytes: the result
    /// then rests on ROM-1 (docs/isa/trust.md), and says so.
    pub rom: Option<String>,
}

impl SetChecked {
    /// The single-function theorem spells out a contiguous domain of size
    /// 2 * fn.size. Use Prog and fn.dom for records with extra typing contexts.
    pub fn contiguous_single(&self) -> bool {
        self.members.len() == 1
            && self.assumed.is_empty()
            && self.image.segs.len() == 1
            && self.members[0].record.size == self.members[0].code.halves.len()
    }
}

/// A callee whose contract is assumed, not proved (unit U9c): its bytes are a segment of the
/// image, its signature is the one in its `.ann`, and nothing checks that the bytes meet it.
pub struct Assumed {
    pub name: String,
    pub code: Code,
    pub sig: crate::sig::Sig,
    /// The signature as the `.ann` header wrote it, on one line, for the output.
    pub sig_text: String,
    /// (Unit U20c, design question 8 (a)) The stops its screen found on a path from the entry
    /// (address, name): the hypothesis states `MeetsStop` with them, and every caller's stops hold
    /// them.
    pub stops: Vec<(u32, String)>,
}

impl Assumed {
    /// `SYM@0xADDR: fn SYM [..] in .. out ..`, as the output lists an assumption; (unit U20c) with
    /// ` (stops NAME@ADDR, ...)` when the callee may stop.
    pub fn show(&self) -> String {
        format!(
            "{}@{:#010x}: {}{}",
            self.name,
            self.code.base,
            self.sig_text,
            if self.stops.is_empty() {
                String::new()
            } else {
                format!(" ({})", cli::stops_text(&self.stops))
            }
        )
    }

    pub fn dom(&self) -> check::Dom {
        assume::dom(&self.code)
    }
}

/// A failure of one function of a set (named), or of the set (the name is empty).
pub type SetError = (String, Failure);

/// (Unit U20b, docs/rv32/u20-noreturn-design.md) The stops, by name: the firmware's functions that
/// never return to their caller (ABORT-1 in docs/isa/trust.md). A call or jump to one at a live point
/// ends the caller's path, and the caller's theorem is `MeetsStop` with the stops it reaches. The
/// ROM's functions of the same names are not stops (their bytes return through a table ESP-IDF
/// fills, design point 4).
pub const STOPS: [&str; 2] = ["abort", "__assert_func"];

/// The stops of the firmware image `elf`: each name of [`STOPS`] that names one function symbol of
/// the image (`STT_FUNC`, in a section), at its address, in increasing order of the address. A name
/// that names none is no stop (no address is one by that name); a name that names several is
/// refused ([`Failure::Set`]), since a call could not be told to go to the stop. An image that
/// cannot be read is [`Failure::Elf`].
pub fn stop_table(elf: &[u8]) -> Result<Vec<(u32, String)>, Failure> {
    let fns = nocompiler_rv::rv32_elf::function_symbols(elf).map_err(Failure::Elf)?;
    let mut out = Vec::new();
    for name in STOPS {
        let at: BTreeSet<u32> = fns
            .iter()
            .filter(|(_, _, n)| n == name)
            .map(|(a, _, _)| *a)
            .collect();
        match at.len() {
            0 => {}
            1 => out.extend(at.into_iter().map(|a| (a, name.to_string()))),
            _ => {
                return Err(Failure::Set(format!(
                    "the stop `{name}` names {} function symbols of the image ({}); a stop is one function",
                    at.len(),
                    at.iter()
                        .map(|a| format!("{a:#010x}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The addresses a function's calls and tail calls go to, found by reading the instructions in
/// order: `jal ra` and `c.jal` go to their own target, and so do `jal x0` and `c.j` when it is
/// outside the function (a tail call, U12); `jalr ra, off(rs)` and `jalr x0, off(rs)` (other than
/// the return) go to `auipc`'s constant plus `off` when `rs` was made by an `auipc` that nothing has
/// written over since. This only picks the
/// callees the function's table gets; the checker decides each call on the types, so a call
/// this misses is refused there, and one it invents costs a table entry that nothing uses.
pub fn call_targets(code: &Code) -> BTreeSet<u32> {
    call_sites(code).into_iter().map(|(_, t)| t).collect()
}

/// Direct ROM dependencies, excluding internal transfers to verified frame fragments.
pub fn rom_call_targets(code: &Code, rom: &rom::Rom) -> Result<BTreeSet<u32>, String> {
    let frame = rom.stack_frame(code)?;
    let size = check::FunctionCode {
        body: code,
        frame: frame.as_ref(),
    }
    .size();
    Ok(scan_calls(code, size).into_values().flatten().collect())
}

/// [`call_targets`] with the parcel index of each call or tail call (unit U20b: the record builder
/// finds the calls to a stop with it).
pub fn call_sites(code: &Code) -> Vec<(usize, u32)> {
    scan_calls(code, code.halves.len())
        .into_iter()
        .filter_map(|(k, t)| t.map(|t| (k, t)))
        .collect()
}

/// Call sites, including unresolved indirect calls eligible for a `target` annotation.
fn scan_calls(code: &Code, size: usize) -> BTreeMap<usize, Option<u32>> {
    use check::{Effect, effect, fetch};
    use nocompiler_rv::rv32::Instr;
    let mut out = BTreeMap::new();
    let mut consts: BTreeMap<u8, u32> = BTreeMap::new();
    let mut k = 0;
    while k < code.halves.len() {
        if code.halves[k] == 0 {
            consts.clear();
            k += 1;
            continue;
        }
        let Some(d) = fetch(code, k) else { break };
        let pc = code.base.wrapping_add(2 * k as u32);
        match (effect(&d.instr), d.instr) {
            (Effect::Auipc(rd, imm), _) => {
                consts.insert(rd, pc.wrapping_add(imm << 12));
            }
            (Effect::Call, Instr::Jal(_, off)) => {
                out.insert(k, Some(pc.wrapping_add(off.signed() as u32)));
                consts.retain(|r, _| check::KEPT[1..].contains(r));
            }
            (Effect::Call, Instr::Jalr(_, rs1, off)) => {
                out.insert(
                    k,
                    consts
                        .get(&rs1.0)
                        .map(|c| c.wrapping_add(off.signed() as u32) & !1),
                );
                consts.retain(|r, _| check::KEPT[1..].contains(r));
            }
            (Effect::Jump(off), _) => {
                let t = pc.wrapping_add(off as u32);
                if t.wrapping_sub(code.base) >= 2 * size as u32 {
                    out.insert(k, Some(t));
                }
            }
            (Effect::Reject, Instr::Jalr(rd, rs1, off)) if rd.0 == 0 => {
                let t = consts
                    .get(&rs1.0)
                    .map(|c| c.wrapping_add(off.signed() as u32) & !1);
                if t.is_none_or(|a| a.wrapping_sub(code.base) >= 2 * size as u32) {
                    out.insert(k, t);
                }
            }
            (Effect::Write(rd, _) | Effect::Load(_, rd, _, _), _) => {
                consts.remove(&rd);
            }
            // a CSR instruction (unit U19a: the checker rejects it) writes rd
            (_, Instr::Csr(_, rd, _, _)) => {
                consts.remove(&rd.0);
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
/// [`call_targets`] and `target` annotations. Callees are checked first so their signatures and
/// full regions are in their callers' tables. The result lists callers first. A cycle among the
/// calls, a name twice, or overlapping segments is [`Failure::Set`].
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
    check_set_rom(elf, None, fns, assumed)
}

/// Where the `.ann` of a jump-table entry comes from: the function of the set, or the assumed
/// callee, that the entry's `jal zero` goes to.
#[derive(Clone, Copy)]
enum Impl {
    Member(usize),
    Assumed(usize),
}

/// [`check_set_assuming`] with the ROM image (unit U17a, [`rom`]). A name the firmware has no
/// function of is looked up in the ROM image. Overlapping ROM segments can share matching bytes
/// in the proof image, while every function keeps its own domain.
/// A call from a function of the set to a jump-table entry of the ROM
/// (`rv32_elf::stub`) whose implementation is in the set, or assumed, adds the entry to the set: a
/// 4-byte function with the implementation's `.ann` (its header; the entry has one instruction),
/// whose `jal zero` is a tail call to the implementation. The functions that reset the chip
/// ([`rom::NORETURN`]) are refused, named or called.
pub fn check_set_rom(
    elf: &[u8],
    rom: Option<&rom::Rom>,
    fns: &[(&str, &str)],
    assumed: &[(&str, &str)],
) -> Result<SetChecked, SetError> {
    let set = |m: String| (String::new(), Failure::Set(m));
    let noreturn: Vec<u32> = rom.map(rom::Rom::noreturn).unwrap_or_default();
    let mut names: BTreeSet<String> = BTreeSet::new();
    for (n, _) in fns {
        if !names.insert(n.to_string()) {
            return Err(set(format!("`{n}` is named twice")));
        }
    }
    let resets = |n: &str| {
        set(format!(
            "`{n}` resets the chip, so it never returns on the chip, though its bytes return; it is refused by name (docs/isa/trust.md, \"The ROM\")"
        ))
    };
    // (U20b) the stops of the image; a stop is neither proved nor assumed
    let stops = stop_table(elf).map_err(|e| (String::new(), e))?;
    let is_stop = |n: &str, c: &Code, r: bool| {
        if !r && stops.iter().any(|(a, _)| *a == c.base) {
            Err(set(format!(
                "`{n}` ({:#010x}) is a stop: it never returns to its caller (ABORT-1, docs/isa/trust.md), a call to it ends the caller's path, and it is neither proved nor assumed",
                c.base
            )))
        } else {
            Ok(())
        }
    };
    // the members: the functions given, then the jump-table entries they call
    let mut mnames: Vec<String> = Vec::new();
    let mut codes: Vec<Code> = Vec::new();
    let mut in_rom: Vec<bool> = Vec::new();
    let mut frames = Vec::new();
    for (n, _) in fns {
        let (c, r) = read_function(elf, rom, n).map_err(|e| (n.to_string(), Failure::Elf(e)))?;
        if r && noreturn.contains(&c.base) {
            return Err(resets(n));
        }
        is_stop(n, &c, r)?;
        let frame = match rom {
            Some(rom) if r => rom
                .stack_frame(&c)
                .map_err(|e| (n.to_string(), Failure::Elf(e)))?,
            _ => None,
        };
        mnames.push(n.to_string());
        codes.push(c);
        in_rom.push(r);
        frames.push(frame);
    }
    let mut anns: Vec<ann::Ann> = fns
        .iter()
        .zip(&in_rom)
        .map(|((n, text), r)| {
            parse_ann(elf, rom, *r, text, bare_name(n))
                .map_err(|e| (n.to_string(), Failure::Ann(e)))
        })
        .collect::<Result<_, _>>()?;
    // the header the `.ann` of each member is for (a jump-table entry's is its implementation's)
    let mut sig_names: Vec<String> = mnames.iter().map(|n| bare_name(n).to_string()).collect();
    // the assumed callees: their bytes, the screen, and the signature of the `.ann`
    let mut acodes: Vec<Code> = Vec::new();
    let mut a_in_rom: Vec<bool> = Vec::new();
    let mut aanns: Vec<ann::Ann> = Vec::new();
    let mut asigs: Vec<(crate::sig::Sig, String)> = Vec::new();
    let mut astops: Vec<Vec<(u32, String)>> = Vec::new();
    for (n, text) in assumed {
        if !names.insert(n.to_string()) {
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
        let (c, r) = read_function(elf, rom, n).map_err(|e| {
            refuse(format!(
                "its bytes cannot be read from the image ({e}); an assumed callee needs its own bytes in the ELF, or in the ROM image (`--rom`) for a ROM function"
            ))
        })?;
        if r && noreturn.contains(&c.base) {
            return Err(resets(n));
        }
        is_stop(n, &c, r)?;
        let a = parse_ann(elf, rom, r, text, bare_name(n))
            .map_err(|e| (n.to_string(), Failure::Ann(e)))?;
        if let Some(target) = a.targets.values().next() {
            return Err((
                n.to_string(),
                Failure::Ann(ann::AnnError {
                    line: target.line,
                    msg: "`target` is available only in a function checked as part of the set, not in an `--assume` annotation".into(),
                }),
            ));
        }
        let sig = infer::signature(bare_name(n), &a).map_err(|rejects| {
            (
                n.to_string(),
                Failure::Record {
                    entry: c.base,
                    rejects,
                },
            )
        })?;
        // (unit U23c) an assumed callee may be `partial`: the hypothesis is then its `MeetsP`, and
        // only a `partial` caller may call it (`Prog.okAS`, `Fn::partial_callee_ok`)
        // (unit U22a, docs/rv32/u22-callee-cap-design.md question 5) a call lends ranges only to a
        // callee the set proves: the contract of an assumed callee is about its real bytes, and the
        // screen sees only constant addresses, not where a lent range's accesses go
        if !sig.borrow.iter().all(check::is_global) {
            return Err(refuse(
                "it borrows a range that is not a global variable; an assumed callee may borrow only global variables (`global SYM ro|rw`, or `borrow ADDR ↦ bytes[N] ro|rw` with numbers): a call lends an argument range only to a callee of the set (unit U22a), whose bytes are checked".into(),
            ));
        }
        let found = assume::screen(&c, &sig, &stops)
            .map_err(|m| refuse(format!("{m}. What the screen checks: {}", assume::WHAT)))?;
        let sig_text = a
            .header
            .iter()
            .map(|h| h.text.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join(" ");
        acodes.push(c);
        a_in_rom.push(r);
        aanns.push(a);
        asigs.push((sig, sig_text));
        astops.push(found);
    }
    let mut targets = Vec::new();
    let mut calls: Vec<BTreeSet<u32>> = Vec::new();
    for (((name, body), ann), frame) in mnames.iter().zip(&codes).zip(&anns).zip(&frames) {
        let code = check::FunctionCode {
            body,
            frame: frame.as_ref(),
        };
        let scanned = scan_calls(body, code.size());
        let explicit = targets::resolve(ann, &scanned, elf, rom, &stops)
            .map_err(|e| (name.clone(), Failure::Ann(e)))?;
        calls.push(
            scanned
                .into_values()
                .flatten()
                .chain(explicit.values().map(|t| t.addr))
                .collect(),
        );
        targets.push(explicit);
    }
    // (unit U17a) the ROM addresses the members call: a jump-table entry to a function of the set
    // or an assumed one joins the set; any other gets the message of its refused call
    let mut rom_calls: BTreeMap<u32, String> = BTreeMap::new();
    let mut missing_stubs = BTreeMap::new();
    let mut assumed_stubs = BTreeSet::new();
    let mut reset_stubs = BTreeSet::new();
    if let Some(r) = rom {
        let rom_fns = nocompiler_rv::rv32_elf::function_symbols(&r.bytes).unwrap_or_default();
        let fn_at = |a: u32| rom_fns.iter().find(|(b, _, _)| *b == a).map(|(_, _, n)| n);
        let given = codes.len();
        for caller in &calls {
            for &t in caller {
                let known = codes.iter().chain(&acodes).any(|c| c.base == t);
                if !check::ROM.contains(&t) || known || rom_calls.contains_key(&t) {
                    continue;
                }
                let st = nocompiler_rv::rv32_elf::stub(&r.bytes, t);
                let resets_at = |a: u32| noreturn.contains(&a);
                let msg = match &st {
                    Ok(s) if resets_at(t) || resets_at(s.target) => {
                        reset_stubs.insert(t);
                        Some(format!(
                            "the call goes to `{}` ({t:#010x}), the ROM's jump-table entry of `{}`, which resets the chip: it never returns on the chip, though its bytes return, and it is refused by name (docs/isa/trust.md, \"The ROM\")",
                            s.name,
                            fn_at(s.target).map_or("?", String::as_str)
                        ))
                    }
                    Ok(s) => {
                        let im = codes[..given]
                            .iter()
                            .position(|c| c.base == s.target)
                            .map(Impl::Member)
                            .or_else(|| {
                                acodes
                                    .iter()
                                    .position(|c| c.base == s.target)
                                    .map(Impl::Assumed)
                            });
                        match im {
                            Some(im) => {
                                let (sig_name, a) = match im {
                                    Impl::Member(i) => (sig_names[i].clone(), anns[i].clone()),
                                    Impl::Assumed(j) => {
                                        assumed_stubs.insert(t);
                                        (bare_name(assumed[j].0).to_string(), aanns[j].clone())
                                    }
                                };
                                if !names.insert(s.name.clone()) {
                                    return Err(set(format!("`{}` is named twice", s.name)));
                                }
                                mnames.push(s.name.clone());
                                codes.push(s.code.clone());
                                in_rom.push(true);
                                sig_names.push(sig_name);
                                anns.push(ann::Ann {
                                    blocks: Vec::new(),
                                    targets: BTreeMap::new(),
                                    ..a
                                });
                                None
                            }
                            None => {
                                let im = fn_at(s.target)
                                    .map_or_else(|| format!("{:#010x}", s.target), String::clone);
                                // (U22a) a firmware function of the same name is named without the prefix
                                let im = if nocompiler_rv::rv32_elf::function(elf, &im).is_ok() {
                                    format!("{ROM_PREFIX}{im}")
                                } else {
                                    im
                                };
                                missing_stubs.insert(t, im.clone());
                                Some(format!(
                                    "the call goes to `{}` ({t:#010x}), the ROM's jump-table entry of `{im}` ({:#010x}): add `--function {im} --ann FILE.ann` (the entry then joins the set with that signature) or `--assume {im}=FILE.ann`",
                                    s.name, s.target
                                ))
                            }
                        }
                    }
                    Err(_) if resets_at(t) => Some(format!(
                        "the call goes to `{}` ({t:#010x}), which resets the chip: it never returns on the chip, though its bytes return, and it is refused by name (docs/isa/trust.md, \"The ROM\")",
                        fn_at(t).map_or("?", String::as_str)
                    )),
                    Err(_) if fn_at(t).is_some() => None,
                    Err(e) => Some(format!(
                        "the call goes to {t:#010x}, in the ROM region, which is neither a jump-table entry ({e}) nor the entry of a function of the ROM image {}",
                        r.path
                    )),
                };
                if let Some(m) = msg {
                    rom_calls.insert(t, m);
                }
            }
        }
        calls.extend(codes[given..].iter().map(call_targets));
        targets.resize_with(codes.len(), targets::Targets::new);
        frames.resize_with(codes.len(), || None);
    }
    let stubs: Vec<String> = mnames[fns.len()..].to_vec();
    // Check each selected function with its own bytes. Only the physical ROM image
    // combines overlapping fragments, including the shared frame helper suffixes.
    let mut rom_parts = Vec::new();
    let mut rom_entries = BTreeMap::new();
    let mut all = Vec::new();
    for ((name, code), &is_rom) in mnames
        .iter()
        .map(String::as_str)
        .chain(assumed.iter().map(|(n, _)| *n))
        .zip(codes.iter().chain(&acodes))
        .zip(in_rom.iter().chain(&a_in_rom))
    {
        if is_rom {
            if let Some(old) = rom_entries.insert(code.base, name) {
                return Err(set(format!(
                    "ROM functions `{old}` and `{name}` have the same entry ({:#010x})",
                    code.base
                )));
            }
            rom_parts.push((name, code));
        } else {
            all.push((name, code.clone()));
        }
    }
    for (body, frame) in codes.iter().zip(&frames) {
        let Some(frame) = frame else { continue };
        let expected = rom::frame_helpers(body.base).expect("validated ROM frame");
        for (spec, segment) in expected.into_iter().zip(&frame.segs) {
            rom_parts.push((spec.name, segment));
        }
    }
    all.extend(rom::merge_segments(rom_parts).map_err(set)?);
    let (image_names, segs): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    let mut image = Image { segs };
    if let Some((i, j)) = image.overlap() {
        return Err(set(if i == j {
            format!("`{}` wraps around the address space", image_names[i])
        } else {
            format!(
                "the code of `{}` ({:#010x}) and of `{}` ({:#010x}) overlaps; the segments of a proof's image must be apart",
                image_names[i], image.segs[i].base, image_names[j], image.segs[j].base
            )
        }));
    }
    // the call graph on the set's functions
    let by_entry: BTreeMap<u32, usize> =
        codes.iter().enumerate().map(|(i, c)| (c.base, i)).collect();
    let a_by_entry: BTreeMap<u32, usize> = acodes
        .iter()
        .enumerate()
        .map(|(i, c)| (c.base, i))
        .collect();
    for (name, explicit) in mnames.iter().zip(&targets) {
        for t in explicit.values() {
            let addr = t.addr;
            let msg = if assumed_stubs.contains(&addr) || a_by_entry.contains_key(&addr) {
                format!(
                    "`target` at {addr:#010x} requires a callee of the closed set; `--assume` cannot supply it"
                )
            } else if noreturn.contains(&addr) || reset_stubs.contains(&addr) {
                format!("`target` cannot designate {addr:#010x}, which resets the chip")
            } else if let Some(im) = missing_stubs.get(&addr) {
                format!(
                    "`target` at {addr:#010x} is a ROM jump-table entry for `{im}`: add `--function {im} --ann FILE.ann` to the closed set"
                )
            } else if !by_entry.contains_key(&addr) {
                format!("`target` address {addr:#010x} is not an entry of the closed set")
            } else {
                continue;
            };
            return Err((
                name.clone(),
                Failure::Ann(ann::AnnError { line: t.line, msg }),
            ));
        }
    }
    let mut edges: Vec<Vec<usize>> = calls
        .iter()
        .enumerate()
        .map(|(i, calls)| {
            let explicit_self = targets[i].values().any(|t| t.addr == codes[i].base);
            calls
                .iter()
                .filter_map(|t| by_entry.get(t).copied())
                .filter(|j| *j != i || explicit_self)
                .collect()
        })
        .collect();
    // the assumed callees each function calls (the callees of the set's functions are above)
    let a_edges: Vec<Vec<usize>> = calls
        .iter()
        .map(|calls| {
            calls
                .iter()
                .filter_map(|t| a_by_entry.get(t).copied())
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
                    "the instruction scan found no call to it ({:#010x}); an assumption that nothing uses is refused so that `proved_assuming` lists only contracts the result depends on",
                    acodes[j].base
                ),
            },
        ));
    }
    let mut component = None;
    let order = match callee_first_order(&edges) {
        Ok(order) => order,
        Err(cyc) => {
            if assumed.is_empty() && !in_rom.contains(&true) && frames.iter().all(Option::is_none) {
                component = recursive::component(&codes, &sig_names, &anns, &cyc);
            }
            if component.is_none() {
                return Err(set(format!(
                    "the functions call each other in a cycle: {}; recursion is not supported outside an adjacent stack-neutral partial tail component",
                    cyc.iter()
                        .map(|j| mnames[*j].as_str())
                        .collect::<Vec<_>>()
                        .join(" -> ")
                )));
            }
            for (a, n) in anns.iter_mut().zip(&sig_names) {
                a.blocks = ann::parse(
                    &format!("#: partial fn {n} [] stack 0\n[at .L{n}_0]\n#: inv []\n"),
                    n,
                )
                .map_err(|e| (n.clone(), Failure::Ann(e)))?
                .blocks;
            }
            // Internal jumps are checked against the combined code at every entry.
            edges.iter_mut().for_each(Vec::clear);
            (0..codes.len()).collect()
        }
    };
    let mut symbols: Vec<(u32, String)> = mnames
        .iter()
        .zip(&codes)
        .map(|(n, c)| (c.base, n.clone()))
        .collect();
    symbols.extend(
        nocompiler_rv::rv32_elf::function_symbols(elf)
            .unwrap_or_default()
            .into_iter()
            .chain(
                rom.and_then(|r| nocompiler_rv::rv32_elf::function_symbols(&r.bytes).ok())
                    .unwrap_or_default(),
            )
            .map(|(a, _, n)| (a, n)),
    );
    let call_names = check::CallNames {
        symbols,
        rom: rom_calls,
    };
    let mut done: BTreeMap<usize, Checked> = BTreeMap::new();
    // (U22c) why each checked member may keep the address of a range it is lent: its own store
    // (`Fn::keeps_borrow`), or a callee of the set that may (a heuristic outside the theorem)
    let mut keeps: BTreeMap<usize, Option<check::Retention>> = BTreeMap::new();
    for &i in &order {
        let name = mnames[i].as_str();
        let mut callees: Vec<check::Callee> = edges[i]
            .iter()
            .map(|j| {
                let m = &done[j];
                check::Callee {
                    name: mnames[*j].clone(),
                    entry: m.record.entry,
                    sig: m.record.sig.clone(),
                    dom: m.record.full_dom(),
                    stops: m.record.stops.clone(),
                    keeps: keeps[j].clone(),
                }
            })
            .collect();
        callees.extend(a_edges[i].iter().map(|j| check::Callee {
            name: assumed[*j].0.to_string(),
            entry: acodes[*j].base,
            sig: asigs[*j].0.clone(),
            dom: assume::dom(&acodes[*j]),
            stops: astops[*j].clone(),
            keeps: Some(check::Retention {
                stored: None,
                reason: "is assumed (`--assume`), so what it does with an address it is lent is not looked at"
                    .into(),
            }),
        }));
        let code = codes[i].clone();
        let function_code = check::FunctionCode {
            body: component.as_ref().unwrap_or(&code),
            frame: frames[i].as_ref(),
        };
        let mut record = infer::build_with_targets(
            function_code,
            name,
            &sig_names[i],
            &anns[i],
            callees,
            call_names.clone(),
            &stops,
            &targets[i],
        )
        .map_err(|rejects| {
            if let Some(body) = &component {
                return recursive::failure(body, &codes, &mnames, rejects);
            }
            (
                name.to_string(),
                Failure::Record {
                    entry: code.base,
                    rejects,
                },
            )
        })?;
        if let Some(body) = &component {
            record.start = ((code.base - body.base) / 2) as usize;
            record.entry = code.base;
        }
        // (U20c) a stop is apart from the function's full region (`Prog.okAS`); the stops it
        // reaches are by `stopOk`, its callees' could be another member's entry only
        if let Some((a, n)) = record
            .stops
            .iter()
            .find(|(a, _)| check::dom_mem(&record.full_dom(), *a))
        {
            return Err(set(format!(
                "the stop `{n}` ({a:#010x}) of `{name}` lies in its full region (its own code or a callee's); a stop is apart from the region of every function that may reach it"
            )));
        }
        let outcome = record.check_in(function_code);
        if let Some(body) = &component
            && !outcome.accepted()
        {
            return Err(recursive::failure(body, &codes, &mnames, outcome.rejects));
        }
        keeps.insert(
            i,
            edges[i]
                .iter()
                .find_map(|j| {
                    keeps[j].as_ref().map(|w| check::Retention {
                        reason: format!("calls `{}`, which {}", mnames[*j], w.reason),
                        stored: None,
                    })
                })
                .or_else(|| record.keeps_borrow_in(function_code)),
        );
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
    let uses_rom = in_rom.iter().chain(&a_in_rom).any(|r| *r);
    let assumed: Vec<Assumed> = assumed
        .iter()
        .zip(acodes)
        .zip(asigs)
        .zip(astops)
        .map(|((((n, _), code), (sig, sig_text)), stops)| Assumed {
            name: n.to_string(),
            code,
            sig,
            sig_text,
            stops,
        })
        .collect();
    image.segs.sort_by_key(|segment| {
        members
            .iter()
            .map(|m| m.code.base)
            .chain(assumed.iter().map(|a| a.code.base))
            .position(|entry| {
                entry
                    .checked_sub(segment.base)
                    .is_some_and(|offset| (offset as usize) / 2 < segment.halves.len())
            })
            .unwrap_or(usize::MAX)
    });
    Ok(SetChecked {
        image,
        members,
        assumed,
        stubs,
        rom: if uses_rom {
            rom.map(|r| r.path.clone())
        } else {
            None
        },
    })
}

/// (Unit U22a, docs/rv32/u22-callee-cap-design.md question 7 (a)) The prefix of a name that picks
/// the ROM image's function when the firmware has one of the same name: `--function rom:NAME`,
/// `--assume rom:NAME=FILE`.
pub const ROM_PREFIX: &str = "rom:";

/// The name a `.ann` header and its labels use: `name` without [`ROM_PREFIX`].
pub fn bare_name(name: &str) -> &str {
    name.strip_prefix(ROM_PREFIX).unwrap_or(name)
}

/// The bytes of the function `name`, and whether they are the ROM image's: the firmware's
/// function of that name, or (unit U17a) when the firmware has none in a section, the ROM image's.
/// The firmware's names for ROM functions are absolute symbols (`NOTYPE`, or `FUNC` such as
/// `__lshrdi3`) at their jump-table entries, which name no bytes of the firmware. (Unit U22a)
/// `rom:NAME` is the ROM image's `NAME`, whatever the firmware has.
fn read_function(elf: &[u8], rom: Option<&rom::Rom>, name: &str) -> Result<(Code, bool), String> {
    if let Some(bare) = name.strip_prefix(ROM_PREFIX) {
        let Some(r) = rom else {
            return Err(format!(
                "`{name}` names the function `{bare}` of the ROM image: give the ROM image, `--rom {}`",
                rom::FILE
            ));
        };
        return nocompiler_rv::rv32_elf::function(&r.bytes, bare)
            .map(|c| (c, true))
            .map_err(|e| format!("in the ROM image {}: {e}", r.path));
    }
    let app_err = match nocompiler_rv::rv32_elf::function(elf, name) {
        Ok(c) => return Ok((c, false)),
        Err(e) => e,
    };
    let own = nocompiler_rv::rv32_elf::function_symbols(elf).map_err(|_| app_err.clone())?;
    if own.iter().any(|(_, _, n)| n == name) {
        return Err(app_err);
    }
    let Some(r) = rom else {
        return Err(match nocompiler_rv::rv32_elf::symbol_addr(elf, name) {
            Ok(a) if check::ROM.contains(&a) => format!(
                "{app_err}; it is at {a:#010x}, in the ROM: give the ROM image, `--rom {}`",
                rom::FILE
            ),
            _ => app_err,
        });
    };
    nocompiler_rv::rv32_elf::function(&r.bytes, name)
        .map(|c| (c, true))
        .map_err(|e| format!("{app_err}; in the ROM image {}: {e}", r.path))
}

/// Read the `.ann` text of the function `sym`, with its `global SYM ro|rw` lines expanded from the
/// data objects of the ELF32 image `elf` (unit U15a, [`ann::expand_globals`]) and `__global_pointer$`
/// replaced with its address in `elf` (unit U15c, [`ann::expand_gp`]), the value gp holds at run time
/// for a ROM function too. (Unit U17b) A name the firmware has no object of is looked up in the ROM
/// image ([`rom::firmware_global`]); the `.ann` of a ROM function (`in_rom`) names the ROM image's
/// objects only ([`rom::Rom::global`]).
fn parse_ann(
    elf: &[u8],
    rom: Option<&rom::Rom>,
    in_rom: bool,
    text: &str,
    sym: &str,
) -> Result<ann::Ann, ann::AnnError> {
    let mut a = ann::parse(text, sym)?;
    ann::expand_gp(&mut a, || {
        nocompiler_rv::rv32_elf::symbol_addr(elf, ann::GP_SYM)
    })?;
    ann::expand_globals(&mut a, |name| match rom {
        Some(r) if in_rom => r.global(name),
        _ => {
            let firmware = || {
                let o = nocompiler_rv::rv32_elf::object(elf, name)?;
                Ok(ann::GlobalObj {
                    addr: o.addr,
                    size: o.size,
                    ro_only: (!o.writable).then(|| {
                        format!(
                            "{name} is in {}, which is not writable (no SHF_WRITE); a store to it does not change it as a store to RAM does",
                            o.section
                        )
                    }),
                })
            };
            match nocompiler_rv::rv32_elf::defined_symbols(elf, name) {
                Ok(defined) => rom::firmware_global(name, firmware, &defined, rom),
                Err(_) => firmware(),
            }
        }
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

pub mod batch_target;
