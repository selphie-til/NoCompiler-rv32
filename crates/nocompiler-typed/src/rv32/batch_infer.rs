//! Propose annotation contracts from the decoded instructions of a linked RV32 ELF.
//!
//! The Rust and Lean checkers decide whether the code meets the proposed
//! contracts, and callers must establish their entry conditions.

use super::ann::GP_SYM;
use super::check::{Effect, Form, GP, IO_HI, IO_LO, KEPT, SP, effect};
use crate::lin::{Lin, Names, Var};
use crate::syntax::{Annot, parse_annot_for};
use crate::target::Target;
use nocompiler_rv::elf::{ET_EXEC, Elf, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE};
use nocompiler_rv::rv32::{BrOp, Reg};
use nocompiler_rv::rv32_elf::{self, Code};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const WORD_LIMIT: i128 = 1 << 32;
const ARGUMENTS: std::ops::Range<u8> = 10..18;
const MAX_CANDIDATES: usize = 8;

/// Generate complete annotation texts in priority order, starting with the
/// empty entry contract. The caller checks every candidate it tries.
pub fn infer(elf: &[u8], name: &str) -> Result<Vec<String>, String> {
    Ok(proposals(elf, name)?.0)
}

/// Keep field hypotheses separate: machine code alone cannot distinguish
/// an ordinary memory buffer from an MMIO device at the loaded address.
pub fn proposals(elf: &[u8], name: &str) -> Result<(Vec<String>, Option<String>), String> {
    let code = rv32_elf::function(elf, name)?;
    let empty = format!("fn {name} [] stack 0");
    if !matches!(parse_annot_for(&empty, Target::Riscv32), Ok(Annot::Sig(sig)) if sig.name == name)
    {
        return Err(format!(
            "{name:?} cannot be written as an annotation symbol"
        ));
    }
    let mut candidates = vec![format!("#: {empty}\n")];
    let graph = Graph::new(&code);
    let mut names = Names::default();
    let args: BTreeMap<_, _> = ARGUMENTS
        .map(|r| (names.fresh(&format!("arg{}", r - 10)), r))
        .collect();
    let sp = names.fresh("entry_sp");
    let gp = names.fresh("entry_gp");
    let iteration = names.fresh("i");
    let entry = State::entry(&args, sp, gp);

    let first = graph.walk(&entry, sp, None);
    let loop_spec = graph.simple_loop(&first, &args, iteration);
    let flow = if let Some(spec) = &loop_spec {
        graph.walk(&entry, sp, Some(spec))
    } else {
        first
    };
    let render = |contract: &Contract, names: &Names| {
        contract.render(name, &graph, &flow, &args, loop_spec.as_ref(), names)
    };
    push_candidate(&mut candidates, render(&Contract::default(), &names));

    let mut uses_gp = false;
    let mut uses_objects = false;
    for (node, state) in graph.nodes.iter().zip(&flow.at) {
        if let Some(access) = node.access()
            && let Some(address) = state
                .as_ref()
                .and_then(|s| s.address(access.base, access.offset))
        {
            uses_gp |= offset_of(&address, gp).is_some();
            uses_objects |= address.terms.is_empty()
                || (address.terms.len() == 1 && address.terms.contains_key(&iteration));
        }
    }
    let gp_addr = if uses_gp {
        rv32_elf::symbol_addr(elf, GP_SYM).ok()
    } else {
        None
    };
    let objects = if uses_objects || gp_addr.is_some() {
        data_objects(elf)
    } else {
        Vec::new()
    };
    let memory = Memory {
        elf,
        graph: &graph,
        flow: &flow,
        args: &args,
        sp,
        gp,
        gp_addr,
        objects: &objects,
        loop_spec: loop_spec.as_ref(),
    };
    if let Some(contract) = memory.contract(false, &mut names) {
        push_candidate(&mut candidates, render(&contract, &names));
    }
    let field = memory
        .contract(true, &mut names)
        .map(|c| render(&c, &names));
    if let Some(s) = &field {
        push_candidate(&mut candidates, s.clone());
    }
    Ok((candidates, field))
}

fn push_candidate(candidates: &mut Vec<String>, candidate: String) {
    if candidates.len() < MAX_CANDIDATES && !candidates.contains(&candidate) {
        candidates.push(candidate);
    }
}

fn annotation_symbol(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_.$".contains(&c))
}

struct Node {
    offset: u32,
    pc: u32,
    effect: Effect,
    next: Option<usize>,
    target: Option<usize>,
}

impl Node {
    fn successors(&self) -> impl Iterator<Item = usize> {
        [self.next, self.target].into_iter().flatten()
    }
}

struct Graph {
    nodes: Vec<Node>,
}

impl Graph {
    fn new(code: &Code) -> Self {
        let mut nodes: Vec<_> = code
            .instructions()
            .into_iter()
            .map(|(pc, decoded)| Node {
                offset: pc.wrapping_sub(code.base),
                pc,
                effect: decoded.map_or(Effect::Reject, |d| effect(&d.instr)),
                next: None,
                target: None,
            })
            .collect();
        let at: BTreeMap<_, _> = nodes.iter().enumerate().map(|(i, n)| (n.pc, i)).collect();
        let size = nodes.len();
        for (i, node) in nodes.iter_mut().enumerate() {
            let offset = match node.effect {
                Effect::Branch(_, _, _, off) | Effect::Jump(off) => Some(off),
                _ => None,
            };
            node.target = offset.and_then(|off| at.get(&node.pc.wrapping_add_signed(off)).copied());
            if !matches!(node.effect, Effect::Jump(_) | Effect::Ret | Effect::Reject) {
                node.next = (i + 1 < size).then_some(i + 1);
            }
        }
        Self { nodes }
    }

    fn walk(&self, entry: &State, sp: Var, loop_spec: Option<&Loop>) -> Flow {
        self.walk_with_fields(entry, sp, loop_spec, &Fields::new())
    }

    fn walk_with_fields(
        &self,
        entry: &State,
        sp: Var,
        loop_spec: Option<&Loop>,
        fields: &Fields,
    ) -> Flow {
        let mut flow = Flow {
            at: vec![None; self.nodes.len()],
            incoming: vec![0; self.nodes.len()],
            stack: 0,
        };
        if let Some(first) = flow.at.first_mut() {
            *first = Some(entry.clone());
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let Some(state) = &mut flow.at[i] else {
                continue;
            };
            if let Some(spec) = loop_spec.filter(|spec| spec.head == i) {
                for &r in &spec.written {
                    state.set(r, None);
                }
                state.set(spec.counter, Some(Lin::var(spec.iteration)));
            }
            let mut after = state.clone();
            after.step(node, sp, fields);
            if let Some(offset) = after.reg(SP).and_then(|e| offset_of(e, sp))
                && (-WORD_LIMIT..=0).contains(&offset)
            {
                flow.stack = flow.stack.max(-offset);
            }
            for j in node.successors().filter(|&j| j > i) {
                flow.add_edge(j, &after);
            }
        }
        flow
    }

    fn simple_loop(&self, flow: &Flow, args: &BTreeMap<Var, u8>, iteration: Var) -> Option<Loop> {
        let mut backs = self.nodes.iter().enumerate().flat_map(|(i, n)| {
            n.successors()
                .filter(move |&j| j <= i && flow.at[i].is_some())
                .map(move |j| (i, j))
        });
        let (latch, head) = backs.next()?;
        if backs.next().is_some() {
            return None;
        }
        let mut body = BTreeSet::from([latch]);
        for i in (head..latch).rev() {
            if self.nodes[i].successors().any(|j| body.contains(&j)) {
                body.insert(i);
            }
        }
        // A single path to the latch, with any loop exit at the head or latch.
        if !body.contains(&head)
            || body.iter().any(|&i| {
                (i != head && i != latch && self.nodes[i].successors().count() != 1)
                    || matches!(self.nodes[i].effect, Effect::Call | Effect::Reject)
            })
        {
            return None;
        }
        let mut writers = BTreeMap::<u8, Vec<Effect>>::new();
        for &i in &body {
            let effect = self.nodes[i].effect;
            if let Effect::Write(r, _) | Effect::Auipc(r, _) | Effect::Load(_, r, _, _) = effect
                && r != 0
            {
                writers.entry(r).or_default().push(effect);
            }
        }
        let before = flow.at[head].as_ref()?;
        let heads_into_body = |edge: Option<usize>| edge.is_some_and(|j| body.contains(&j));
        let guard = |i: usize, continues_if_taken: bool| {
            let Effect::Branch(op, left, right, _) = self.nodes[i].effect else {
                return None;
            };
            match (op, continues_if_taken) {
                (BrOp::Bne, true) | (BrOp::Beq, false) => Some((left, right, false)),
                (BrOp::Bltu, true) | (BrOp::Bgeu, false) => Some((left, right, true)),
                _ => None,
            }
        };
        let top_test = head != latch
            && matches!(self.nodes[head].effect, Effect::Branch(..))
            && heads_into_body(self.nodes[head].next) != heads_into_body(self.nodes[head].target);
        let (left, right, ordered) = if top_test {
            guard(head, heads_into_body(self.nodes[head].target))?
        } else {
            guard(latch, self.nodes[latch].target == Some(head))?
        };
        let mut choices = vec![(left, right)];
        if !ordered {
            choices.push((right, left));
        }
        for (counter, bound_reg) in choices {
            if KEPT.contains(&counter)
                || writers.contains_key(&bound_reg)
                || !matches!(writers.get(&counter).map(Vec::as_slice),
                    Some([Effect::Write(_, Form::Addi(r, 1))]) if *r == counter)
            {
                continue;
            }
            let Some(start) = before.reg(counter).and_then(Lin::as_const) else {
                continue;
            };
            let Some(bound) = before.reg(bound_reg).cloned() else {
                continue;
            };
            let start = start.rem_euclid(WORD_LIMIT);
            let bound = if let Some(n) = bound.as_const() {
                let n = n.rem_euclid(WORD_LIMIT);
                if n < start || (!top_test && n == start) {
                    continue;
                }
                Lin::konst(n)
            } else if top_test
                && start == 0
                && bound.as_var().is_some_and(|v| args.contains_key(&v))
            {
                bound
            } else {
                continue;
            };
            return Some(Loop {
                head,
                body,
                counter,
                iteration,
                written: writers.into_keys().collect(),
                start,
                bound,
                top_test,
            });
        }
        None
    }
}

struct Loop {
    head: usize,
    body: BTreeSet<usize>,
    counter: u8,
    iteration: Var,
    written: Vec<u8>,
    start: i128,
    bound: Lin,
    top_test: bool,
}

struct Flow {
    at: Vec<Option<State>>,
    incoming: Vec<usize>,
    stack: i128,
}

impl Flow {
    fn add_edge(&mut self, to: usize, from: &State) {
        self.incoming[to] += 1;
        match &mut self.at[to] {
            Some(existing) => existing.merge(from),
            slot @ None => *slot = Some(from.clone()),
        }
    }
}

#[derive(Clone)]
struct State {
    regs: [Option<Lin>; 32],
    slots: BTreeMap<i128, Lin>,
}

impl State {
    fn entry(args: &BTreeMap<Var, u8>, sp: Var, gp: Var) -> Self {
        let mut state = Self {
            regs: Default::default(),
            slots: BTreeMap::new(),
        };
        state.regs[0] = Some(Lin::konst(0));
        for (&v, &r) in args {
            state.set(r, Some(Lin::var(v)));
        }
        state.set(SP, Some(Lin::var(sp)));
        state.set(GP, Some(Lin::var(gp)));
        state
    }

    fn reg(&self, r: u8) -> Option<&Lin> {
        self.regs[usize::from(r)].as_ref()
    }

    fn set(&mut self, r: u8, word: Option<Lin>) {
        if r != 0 {
            self.regs[usize::from(r)] = word;
        }
    }

    fn merge(&mut self, other: &Self) {
        for (a, b) in self.regs.iter_mut().zip(&other.regs) {
            if a != b {
                *a = None;
            }
        }
        self.slots.retain(|k, v| other.slots.get(k) == Some(v));
    }

    fn address(&self, r: u8, offset: i32) -> Option<Lin> {
        self.reg(r)?.add_const(i128::from(offset))
    }

    fn form(&self, form: Form) -> Option<Lin> {
        let constant = |r| Some(self.reg(r)?.as_const()?.rem_euclid(WORD_LIMIT));
        match form {
            Form::Const(value) => Some(Lin::konst(value.into())),
            Form::Addi(r, n) => self.address(r, n),
            Form::Add(a, b) => self.reg(a)?.add(self.reg(b)?),
            Form::Sub(a, b) => self.reg(a)?.sub(self.reg(b)?),
            Form::Slli(r, n) => self.reg(r)?.scale(1 << n),
            Form::Sll(r, n) => self.reg(r)?.scale(1 << (constant(n)? & 31)),
            Form::Mul(a, b) => match (constant(a), constant(b)) {
                (Some(n), _) => self.reg(b)?.scale(n as u32 as i32 as i128),
                (_, Some(n)) => self.reg(a)?.scale(n as u32 as i32 as i128),
                _ => None,
            },
            Form::Xori(r, n) => Some(Lin::konst(constant(r)? ^ i128::from(n as u32))),
            Form::Andi(r, n) => Some(Lin::konst(constant(r)? & i128::from(n as u32))),
            Form::And(a, b) => Some(Lin::konst(constant(a)? & constant(b)?)),
            Form::Srli(r, n) => Some(Lin::konst(constant(r)? >> n)),
            Form::Srl(r, n) => Some(Lin::konst(constant(r)? >> (constant(n)? & 31))),
            _ => None,
        }
    }

    fn step(&mut self, node: &Node, sp: Var, fields: &Fields) {
        match node.effect {
            Effect::Write(rd, f) => {
                self.set(rd, self.form(f));
                if rd == SP {
                    if let Some(top) = self.reg(SP).and_then(|e| offset_of(e, sp)) {
                        self.slots.retain(|addr, _| *addr >= top);
                    } else {
                        self.slots.clear();
                    }
                }
            }
            Effect::Auipc(rd, n) => {
                let address = node.pc.wrapping_add(n << 12);
                self.set(rd, Some(Lin::konst(i128::from(address))));
            }
            Effect::Load(op, rd, base, off) => {
                let value = self
                    .address(base, off)
                    .filter(|_| op.width() == 4)
                    .and_then(|addr| {
                        if let Some(offset) = offset_of(&addr, sp) {
                            self.slots.get(&offset).cloned()
                        } else if let Some((&base, &1)) = addr.terms.first_key_value()
                            && addr.terms.len() == 1
                        {
                            fields.get(&(base, addr.konst)).copied().map(Lin::var)
                        } else {
                            None
                        }
                    });
                self.set(rd, value);
            }
            Effect::Store(op, base, src, off) => {
                if let Some(k) = self
                    .address(base, off)
                    .and_then(|addr| offset_of(&addr, sp))
                    && (-WORD_LIMIT..=0).contains(&k)
                {
                    self.slots
                        .retain(|&slot, _| slot + 4 <= k || k + i128::from(op.width()) <= slot);
                    if op.width() == 4
                        && let Some(value) = self.reg(src).cloned()
                    {
                        self.slots.insert(k, value);
                    }
                }
            }
            Effect::Call => {
                for r in 1..32 {
                    if r == 1 || !KEPT.contains(&r) {
                        self.set(r, None);
                    }
                }
            }
            _ => {}
        }
    }
}

fn offset_of(expr: &Lin, base: Var) -> Option<i128> {
    (expr.terms.len() == 1 && expr.terms.get(&base) == Some(&1)).then_some(expr.konst)
}

#[derive(Clone, Copy)]
struct Access {
    base: u8,
    offset: i32,
    width: i128,
    write: bool,
}

impl Node {
    fn access(&self) -> Option<Access> {
        let (base, offset, width, write) = match self.effect {
            Effect::Load(op, _, base, offset) => (base, offset, op.width(), false),
            Effect::Store(op, base, _, offset) => (base, offset, op.width(), true),
            _ => return None,
        };
        Some(Access {
            base,
            offset,
            width: width.into(),
            write,
        })
    }
}

struct DataObject {
    name: String,
    start: i128,
    end: i128,
    writable: bool,
}

fn data_objects(elf: &[u8]) -> Vec<DataObject> {
    let Ok(elf) = Elf::parse(elf) else {
        return Vec::new();
    };
    if elf.e_type != ET_EXEC {
        return Vec::new();
    }
    const STT_OBJECT: u8 = 1;
    let mut counts = BTreeMap::new();
    for sym in elf.symbols.iter().filter(|s| s.kind == STT_OBJECT) {
        *counts.entry(sym.name.as_str()).or_insert(0usize) += 1;
    }
    let mut objects: Vec<_> = elf
        .symbols
        .iter()
        .filter(|s| s.kind == STT_OBJECT)
        .filter_map(|s| {
            if s.shndx == 0
                || s.shndx >= 0xff00
                || s.size == 0
                || counts[s.name.as_str()] != 1
                || !annotation_symbol(&s.name)
            {
                return None;
            }
            let section = elf.sections.get(usize::from(s.shndx))?;
            let end = s.value + s.size;
            if end > WORD_LIMIT as u64
                || section.flags & SHF_ALLOC == 0
                || section.flags & SHF_EXECINSTR != 0
                || !(section.addr <= s.value && end <= section.addr + section.size)
            {
                return None;
            }
            Some(DataObject {
                name: s.name.clone(),
                start: s.value.into(),
                end: end.into(),
                writable: section.flags & SHF_WRITE != 0,
            })
        })
        .collect();
    objects.sort_by(|a, b| (a.end - a.start, &a.name).cmp(&(b.end - b.start, &b.name)));
    objects
}

type Fields = BTreeMap<(Var, i128), Var>;

struct Memory<'a> {
    elf: &'a [u8],
    graph: &'a Graph,
    flow: &'a Flow,
    args: &'a BTreeMap<Var, u8>,
    sp: Var,
    gp: Var,
    gp_addr: Option<u32>,
    objects: &'a [DataObject],
    loop_spec: Option<&'a Loop>,
}

impl Memory<'_> {
    fn contract(&self, with_fields: bool, names: &mut Names) -> Option<Contract> {
        let fields = if with_fields {
            self.possible_fields(names)
        } else {
            Fields::new()
        };
        if with_fields && fields.is_empty() {
            return None;
        }
        let extended;
        let flow = if fields.is_empty() {
            self.flow
        } else {
            extended = self.graph.walk_with_fields(
                self.flow.at.first()?.as_ref()?,
                self.sp,
                self.loop_spec,
                &fields,
            );
            &extended
        };
        let mut contract = Contract::default();
        let field_vars: BTreeSet<_> = fields.values().copied().collect();
        let mut used_fields = BTreeSet::new();
        let mut null_tests = BTreeSet::new();
        for (i, (node, state)) in self.graph.nodes.iter().zip(&flow.at).enumerate() {
            let Some(state) = state else { continue };
            if let Effect::Branch(BrOp::Beq | BrOp::Bne, a, b, _) = node.effect {
                for (a, b) in [(a, b), (b, a)] {
                    if state.reg(b).and_then(Lin::as_const) == Some(0)
                        && let Some(v) = state.reg(a).and_then(Lin::as_var)
                    {
                        null_tests.insert(v);
                    }
                }
            }
            let Some(access) = node.access() else {
                continue;
            };
            let Some(address) = state.address(access.base, access.offset) else {
                continue;
            };
            if offset_of(&address, self.sp).is_some() {
                continue;
            }
            if let Some(offset) = offset_of(&address, self.gp) {
                if let Some(gp) = self.gp_addr {
                    let address = (i128::from(gp) + offset).rem_euclid(WORD_LIMIT);
                    contract.needs_gp |= self.add_global(&mut contract.globals, address, access);
                }
                continue;
            }
            let loop_spec = self
                .loop_spec
                .filter(|spec| spec.body.contains(&i) && (!spec.top_test || i != spec.head));
            let mut address = address;
            let stride =
                loop_spec.map_or(0, |spec| address.terms.remove(&spec.iteration).unwrap_or(0));
            if let Some(constant) = address.as_const() {
                if stride == 0 {
                    self.add_global(
                        &mut contract.globals,
                        constant.rem_euclid(WORD_LIMIT),
                        access,
                    );
                } else if let Some(spec) = loop_spec
                    && let Some(bound) = spec.bound.as_const()
                    && let Some((low, high)) =
                        access_interval(constant, stride, spec.start, bound, access.width)
                {
                    self.add_global_range(&mut contract.globals, low, high, access.write);
                }
                continue;
            }
            let Some((&base, &1)) = address.terms.first_key_value() else {
                continue;
            };
            if address.terms.len() != 1
                || !(self.args.contains_key(&base) || field_vars.contains(&base))
            {
                continue;
            }
            // An index added to an absolute address must not turn a device
            // or an ELF section into a caller-supplied RAM capability.
            let offset = address.konst.rem_euclid(WORD_LIMIT);
            if (IO_LO..IO_HI).contains(&offset)
                || (offset != 0
                    && Elf::parse(self.elf).ok()?.sections.iter().any(|sec| {
                        sec.flags & SHF_ALLOC != 0
                            && sec.addr != 0
                            && (sec.addr..sec.addr.saturating_add(sec.size))
                                .contains(&(offset as u64))
                    }))
            {
                return None;
            }
            let range = contract.borrows.entry(base).or_default();
            range.add(address.konst, stride, access, loop_spec)?;
            if field_vars.contains(&base) {
                used_fields.insert(base);
            }
        }
        if contract.borrows.keys().any(|v| null_tests.contains(v)) {
            return None;
        }
        if with_fields && used_fields.is_empty() {
            return None;
        }
        for ((base, offset), field) in fields {
            if used_fields.contains(&field) {
                let range = contract.borrows.get_mut(&base)?;
                // A mutable parent could have changed this word before the load.
                if range.write {
                    return None;
                }
                range.fields.insert(offset, field);
            }
        }
        Some(contract)
    }

    fn possible_fields(&self, names: &mut Names) -> Fields {
        let mut fields = Fields::new();
        for (node, state) in self.graph.nodes.iter().zip(&self.flow.at) {
            let Effect::Load(op, rd, base, off) = node.effect else {
                continue;
            };
            if op.width() != 4 || rd == 0 {
                continue;
            }
            let Some(address) = state.as_ref().and_then(|s| s.address(base, off)) else {
                continue;
            };
            if let Some((&arg, &1)) = address.terms.first_key_value()
                && address.terms.len() == 1
                && self.args.contains_key(&arg)
            {
                let index = fields.len();
                fields
                    .entry((arg, address.konst))
                    .or_insert_with(|| names.fresh(&format!("field{index}")));
            }
        }
        fields
    }

    fn add_global(
        &self,
        globals: &mut BTreeMap<String, bool>,
        address: i128,
        access: Access,
    ) -> bool {
        if access.width == 4 && IO_LO <= address && address + access.width <= IO_HI {
            // The existing checker determines the permissions for a peripheral access.
            return true;
        }
        self.add_global_range(globals, address, address + access.width, access.write)
    }

    fn add_global_range(
        &self,
        globals: &mut BTreeMap<String, bool>,
        low: i128,
        high: i128,
        write: bool,
    ) -> bool {
        let Some(obj) = self.objects.iter().find(|o| {
            o.start <= low
                && high <= o.end
                && (!write || o.writable)
                && (o.end <= IO_LO || IO_HI <= o.start)
        }) else {
            return false;
        };
        *globals.entry(obj.name.clone()).or_default() |= write;
        true
    }
}

#[derive(Default)]
struct Contract {
    globals: BTreeMap<String, bool>,
    needs_gp: bool,
    borrows: BTreeMap<Var, Borrow>,
}

impl Contract {
    fn render(
        &self,
        function: &str,
        graph: &Graph,
        flow: &Flow,
        args: &BTreeMap<Var, u8>,
        loop_spec: Option<&Loop>,
        names: &Names,
    ) -> String {
        let mut vars = BTreeSet::new();
        let bound = loop_spec.and_then(|spec| spec.bound.as_var());
        vars.extend(bound);
        for (&base, range) in &self.borrows {
            vars.insert(base);
            vars.extend(range.fields.values().copied());
        }
        let params = vars
            .iter()
            .map(|&v| names.name(v))
            .collect::<Vec<_>>()
            .join(", ");
        let mut out = format!("#: fn {function} [{params}]");
        let mut inputs: Vec<_> = args
            .iter()
            .filter(|(v, _)| vars.contains(v))
            .map(|(&v, &r)| format!("{}: int({})", Reg(r), names.name(v)))
            .collect();
        if self.needs_gp {
            inputs.push(format!("gp: int({GP_SYM})"));
        }
        if !inputs.is_empty() {
            write!(out, " in {}", inputs.join(", ")).unwrap();
        }
        writeln!(out, " stack {}", flow.stack).unwrap();
        let mut facts = Vec::new();
        if let Some(v) = bound {
            // Every input word has this unsigned representative.
            facts.push(format!("0 <= {} < 2^32", names.name(v)));
        }
        for (global, &write) in &self.globals {
            writeln!(out, "#:   global {global} {}", mode(write)).unwrap();
        }
        let mut borrows = Vec::new();
        for (&base, range) in &self.borrows {
            let Some(low) = range.low else { continue };
            let start = Lin::var(base).add_const(low).unwrap();
            let size = range.length(low);
            let mut cap = format!(
                "{} ↦ bytes[{}] {}",
                start.display(names),
                size.display(names),
                mode(range.write),
            );
            if !range.fields.is_empty() {
                let fields = range
                    .fields
                    .iter()
                    .map(|(&offset, &value)| {
                        format!("{}: int({})", offset - low, names.name(value))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(cap, " {{{fields}}}").unwrap();
            }
            borrows.push(cap);
            if let Some((width, offset)) = range.alignment {
                let expr = Lin::var(base).add_const(offset).unwrap();
                facts.push(format!("{width} | ({})", expr.display(names)));
            }
        }
        if !borrows.is_empty() {
            writeln!(out, "#:   borrow {}", borrows.join(", ")).unwrap();
        }
        if !facts.is_empty() {
            writeln!(out, "#:   where {}", facts.join(", ")).unwrap();
        }
        for (i, node) in graph.nodes.iter().enumerate() {
            if let Some(spec) = loop_spec.filter(|spec| spec.head == i) {
                let bound = spec.bound.display(names);
                let test = if spec.top_test { "<=" } else { "<" };
                let counter = Reg(spec.counter);
                let var = names.name(spec.iteration);
                writeln!(
                    out,
                    "[at .L{function}_{:x}]\n#: inv [{var}] {counter}: int({var}) where {} <= {var} {test} {bound} decreases {bound} - {var}",
                    node.offset, spec.start,
                )
                .unwrap();
            } else if flow.incoming[i] > 1 {
                writeln!(out, "[at .L{function}_{:x}]\n#: join", node.offset).unwrap();
            }
        }
        out
    }
}

fn mode(write: bool) -> &'static str {
    if write { "rw" } else { "ro" }
}

#[derive(Default)]
struct Borrow {
    low: Option<i128>,
    high: Option<i128>,
    dynamic_high: Option<(Var, i128, i128)>,
    write: bool,
    alignment: Option<(i128, i128)>,
    fields: BTreeMap<i128, Var>,
}

impl Borrow {
    fn add(
        &mut self,
        offset: i128,
        stride: i128,
        access: Access,
        spec: Option<&Loop>,
    ) -> Option<()> {
        if !(-WORD_LIMIT..WORD_LIMIT).contains(&offset)
            || !(-WORD_LIMIT..WORD_LIMIT).contains(&stride)
        {
            return None;
        }
        let (low, high) = if stride == 0 {
            (offset, Some(offset.checked_add(access.width)?))
        } else {
            let spec = spec?;
            if stride % access.width != 0 {
                return None;
            }
            if let Some(bound) = spec.bound.as_const() {
                let (low, high) = access_interval(offset, stride, spec.start, bound, access.width)?;
                (low, Some(high))
            } else {
                if stride < 0 || spec.start != 0 {
                    return None;
                }
                let bound = spec.bound.as_var()?;
                let end = offset.checked_add(access.width)?.checked_sub(stride)?;
                self.dynamic_high = Some(match self.dynamic_high {
                    Some((old_bound, old_stride, old_end))
                        if (old_bound, old_stride) == (bound, stride) =>
                    {
                        (bound, stride, old_end.max(end))
                    }
                    None => (bound, stride, end),
                    _ => return None,
                });
                (offset, None)
            }
        };
        self.low = Some(self.low.map_or(low, |old| old.min(low)));
        if let Some(high) = high {
            self.high = Some(self.high.map_or(high, |old| old.max(high)));
        }
        if self.length(self.low?).konst > WORD_LIMIT {
            return None;
        }
        self.write |= access.write;
        if access.width > 1 {
            let residue = offset.rem_euclid(access.width);
            if let Some((width, old)) = self.alignment
                && (old - residue) % width.min(access.width) != 0
            {
                return None;
            }
            if self.alignment.is_none_or(|(width, _)| width < access.width) {
                self.alignment = Some((access.width, residue));
            }
        }
        Some(())
    }

    fn length(&self, low: i128) -> Lin {
        let fixed = self.high.unwrap_or(low).max(low);
        if let Some((bound, stride, end)) = self.dynamic_high {
            Lin::var(bound)
                .scale(stride)
                .unwrap()
                .add_const(end.max(fixed) - low)
                .unwrap()
        } else {
            Lin::konst(fixed - low)
        }
    }
}

fn access_interval(
    offset: i128,
    stride: i128,
    start: i128,
    bound: i128,
    width: i128,
) -> Option<(i128, i128)> {
    if start >= bound {
        return None;
    }
    let first = stride.checked_mul(start)?.checked_add(offset)?;
    let last = stride.checked_mul(bound - 1)?.checked_add(offset)?;
    Some((first.min(last), first.max(last).checked_add(width)?))
}
