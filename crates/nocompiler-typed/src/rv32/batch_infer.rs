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
    propose_image(elf, name, false)
}

/// The pinned ROM's SRAM sections lack SHF_ALLOC. Use its address layout
/// for candidates. Rom::global checks each named object again at admission.
pub fn rom_proposals(
    rom: &super::rom::Rom,
    name: &str,
) -> Result<(Vec<String>, Option<String>), String> {
    propose_image(&rom.bytes, name, true)
}

fn propose_image(
    elf: &[u8],
    name: &str,
    rom: bool,
) -> Result<(Vec<String>, Option<String>), String> {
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
    let mut uses_gp = false;
    let mut uses_objects = false;
    for (node, state) in graph.nodes.iter().zip(&flow.at) {
        if let Some(access) = node.access()
            && let Some(address) = state
                .as_ref()
                .and_then(|s| s.address(access.base, access.offset))
        {
            uses_gp |= address.terms.contains_key(&gp);
            uses_objects |= address.terms.is_empty()
                || (address.terms.len() == 1 && address.terms.contains_key(&iteration));
        }
        if let (Some(state), Some(access)) = (state, node.access()) {
            uses_objects |= state.access_range(access).is_some();
        }
    }
    let gp_addr = if uses_gp
        || loop_spec.as_ref().is_some_and(|spec| {
            spec.affine
                .values()
                .any(|expr| expr.terms.contains_key(&gp))
        }) {
        rv32_elf::symbol_addr(elf, GP_SYM).ok()
    } else {
        None
    };
    let objects = if uses_objects || gp_addr.is_some() {
        data_objects(elf, rom)
    } else {
        Vec::new()
    };
    let memory = Memory {
        elf,
        graph: &graph,
        flow: &flow,
        entry: &entry,
        args: &args,
        sp,
        gp,
        gp_addr,
        objects: &objects,
        loop_spec: loop_spec.as_ref(),
    };
    let render = |contract: &Contract, names: &Names, typed_joins| {
        memory.render(name, contract, names, typed_joins)
    };
    push_candidate(&mut candidates, render(&Contract::default(), &names, false));
    push_candidate(&mut candidates, render(&Contract::default(), &names, true));
    // A straight-line assertion failure has no normal exit. Keep the
    // original entry unconstrained and let the checker verify the stop.
    if let Some((last, prefix)) = graph.nodes.split_last()
        && matches!(last.effect, Effect::Call)
        && prefix.iter().all(|n| {
            matches!(
                n.effect,
                Effect::Write(..) | Effect::Auipc(..) | Effect::Store(..)
            )
        })
        && let [(site, target)] = super::call_sites(&code).as_slice()
        && 2 * site == last.offset as usize
        && super::stop_table(elf).is_ok_and(|stops| stops.iter().any(|(a, _)| a == target))
    {
        push_candidate(
            &mut candidates,
            format!("#: fn {name} [] ensures false stack {}\n", flow.stack),
        );
    }
    if let Some(contract) = memory.contract(false, &mut names) {
        push_candidate(&mut candidates, render(&contract, &names, false));
        push_candidate(&mut candidates, render(&contract, &names, true));
    }
    let field = memory
        .contract(true, &mut names)
        .map(|c| render(&c, &names, false));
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
    back_edges: BTreeSet<(usize, usize)>,
    order: Vec<usize>,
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
        // Backward jumps into shared tails participate in the forward analysis.
        // Only edges whose destination can reach their source close a cycle.
        let mut reachable = BTreeMap::new();
        let mut back_edges = BTreeSet::new();
        for (i, node) in nodes.iter().enumerate() {
            for j in node.successors().filter(|&j| j <= i) {
                let from_target = reachable.entry(j).or_insert_with(|| {
                    let mut seen = BTreeSet::new();
                    let mut pending = vec![j];
                    while let Some(k) = pending.pop() {
                        if seen.insert(k) {
                            pending.extend(nodes[k].successors());
                        }
                    }
                    seen
                });
                if from_target.contains(&i) {
                    back_edges.insert((i, j));
                }
            }
        }
        let mut indegree = vec![0; nodes.len()];
        for (i, node) in nodes.iter().enumerate() {
            for j in node.successors().filter(|&j| !back_edges.contains(&(i, j))) {
                indegree[j] += 1;
            }
        }
        let mut ready: BTreeSet<_> = (0..nodes.len()).filter(|&i| indegree[i] == 0).collect();
        let mut order = Vec::with_capacity(nodes.len());
        while let Some(i) = ready.pop_first() {
            order.push(i);
            for j in nodes[i]
                .successors()
                .filter(|&j| !back_edges.contains(&(i, j)))
            {
                indegree[j] -= 1;
                if indegree[j] == 0 {
                    ready.insert(j);
                }
            }
        }
        Self {
            nodes,
            back_edges,
            order,
        }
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
        for &i in &self.order {
            let node = &self.nodes[i];
            let Some(state) = &mut flow.at[i] else {
                continue;
            };
            if let Some(spec) = loop_spec.filter(|spec| spec.head == i) {
                state.ranges.clear();
                for &r in &spec.written {
                    state.set(r, spec.affine.get(&r).cloned());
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
            for j in node
                .successors()
                .filter(|&j| !self.back_edges.contains(&(i, j)))
            {
                if node.target != node.next && matches!(node.effect, Effect::Branch(..)) {
                    let mut edge = after.clone();
                    edge.refine_branch(node.effect, node.target == Some(j));
                    flow.add_edge(j, &edge);
                } else {
                    flow.add_edge(j, &after);
                }
            }
        }
        flow
    }

    fn simple_loop(&self, flow: &Flow, args: &BTreeMap<Var, u8>, iteration: Var) -> Option<Loop> {
        let [(latch, head)] = self
            .back_edges
            .iter()
            .copied()
            .filter(|&(i, _)| flow.at[i].is_some())
            .collect::<Vec<_>>()[..]
        else {
            return None;
        };
        let mut body = BTreeSet::from([latch]);
        for i in (head..latch).rev() {
            if self.nodes[i].successors().any(|j| body.contains(&j)) {
                body.insert(i);
            }
        }
        // Updates must occur on every path from the head to the latch.
        if !body.contains(&head)
            || body
                .iter()
                .any(|&i| matches!(self.nodes[i].effect, Effect::Call | Effect::Reject))
        {
            return None;
        }
        let mut writers = BTreeMap::<u8, Vec<(usize, Effect)>>::new();
        for &i in &body {
            let effect = self.nodes[i].effect;
            if let Effect::Write(r, _) | Effect::Auipc(r, _) | Effect::Load(_, r, _, _) = effect
                && r != 0
            {
                writers.entry(r).or_default().push((i, effect));
            }
        }
        let update = |reg| {
            let [(site, Effect::Write(_, Form::Addi(src, step)))] = writers.get(&reg)?.as_slice()
            else {
                return None;
            };
            if *src != reg {
                return None;
            }
            let mut seen = BTreeSet::new();
            let mut pending = vec![head];
            while let Some(i) = pending.pop() {
                if i != *site && body.contains(&i) && seen.insert(i) {
                    if i == latch {
                        return None;
                    }
                    pending.extend(self.nodes[i].successors());
                }
            }
            Some(*step)
        };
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
        for (counter, bound_reg, reversed) in [(left, right, false), (right, left, true)] {
            if KEPT.contains(&counter) || writers.contains_key(&bound_reg) {
                continue;
            }
            let Some(step @ (-1 | 1)) = update(counter) else {
                continue;
            };
            let down = step == -1;
            if ordered && reversed != down {
                continue;
            }
            let Some(counter_start) = before.reg(counter).cloned() else {
                continue;
            };
            let Some(stop) = before.reg(bound_reg).cloned() else {
                continue;
            };
            let mut affine = BTreeMap::new();
            if let Some(initial) = counter_start.as_const() {
                let initial = initial.rem_euclid(WORD_LIMIT);
                for &r in writers
                    .keys()
                    .filter(|&&r| r != counter && !KEPT.contains(&r) && r != 1)
                {
                    if let Some(delta) = update(r)
                        && let Some(base) = before.reg(r)
                        && let Some(expr) = Lin::var(iteration)
                            .add_const(-initial)
                            .and_then(|relative| {
                                relative.scale(i128::from(delta) * i128::from(step))
                            })
                            .and_then(|shift| base.add(&shift))
                    {
                        affine.insert(r, expr);
                    }
                }
            }
            let (low, high) = if down {
                (stop, counter_start)
            } else {
                (counter_start, stop)
            };
            let Some(low) = low.as_const().map(|n| n.rem_euclid(WORD_LIMIT)) else {
                continue;
            };
            let high = if let Some(n) = high.as_const() {
                let n = n.rem_euclid(WORD_LIMIT);
                if n < low || (!top_test && n == low) {
                    continue;
                }
                Lin::konst(n)
            } else if low == 0
                && high.as_var().is_some_and(|v| args.contains_key(&v))
                && (top_test
                    || self.nonzero_entry(flow, head, if down { counter } else { bound_reg }))
            {
                high
            } else {
                continue;
            };
            let mut access_body = BTreeSet::new();
            let mut pending = vec![head];
            while let Some(i) = pending.pop() {
                if access_body.insert(i) && i != latch {
                    pending.extend(
                        self.nodes[i]
                            .successors()
                            .filter(|j| i != head || !top_test || body.contains(j)),
                    );
                }
            }
            let mut written = BTreeSet::new();
            for node in &self.nodes[head..=latch] {
                match node.effect {
                    Effect::Write(r, _) | Effect::Auipc(r, _) | Effect::Load(_, r, _, _) => {
                        written.insert(r);
                    }
                    Effect::Call => {
                        written.extend((1..32).filter(|r| *r == 1 || !KEPT.contains(r)))
                    }
                    _ => {}
                }
            }
            // The checker forgets registers written anywhere in the loop's interval.
            // A write on an exit path leaves the register unchanged at the head.
            for &r in &written {
                if r != 0
                    && r != 1
                    && !KEPT.contains(&r)
                    && !writers.contains_key(&r)
                    && let Some(expr) = before.reg(r)
                {
                    affine.insert(r, expr.clone());
                }
            }
            return Some(Loop {
                head,
                body: access_body,
                counter,
                iteration,
                written,
                affine,
                low,
                high,
                down,
                top_test,
            });
        }
        None
    }

    fn nonzero_entry(&self, flow: &Flow, head: usize, reg: u8) -> bool {
        // A bottom-tested loop must exclude zero through control flow, since
        // an unsigned zero entry can wrap on the first update.
        if head == 0 || flow.incoming[head] != 1 {
            return false;
        }
        self.nodes.iter().enumerate().any(|(i, node)| {
            let Effect::Branch(op, a, b, _) = node.effect else {
                return false;
            };
            flow.at[i].is_some()
                && !self.back_edges.contains(&(i, head))
                && [(a, b), (b, a)].contains(&(reg, 0))
                && match op {
                    BrOp::Beq => node.next == Some(head),
                    BrOp::Bne => node.target == Some(head),
                    _ => false,
                }
        })
    }
}

struct Loop {
    head: usize,
    body: BTreeSet<usize>,
    counter: u8,
    iteration: Var,
    written: BTreeSet<u8>,
    affine: BTreeMap<u8, Lin>,
    low: i128,
    high: Lin,
    down: bool,
    top_test: bool,
}

impl Loop {
    /// The iteration variable at the head on a path that enters the body.
    fn access_bounds(&self) -> Option<(i128, i128)> {
        let high = self.high.as_const()?;
        let shift = i128::from(self.down);
        Some((self.low + shift, high + shift))
    }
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
    ranges: BTreeMap<u8, (i128, i128)>,
    nonzero: BTreeSet<Var>,
}

impl State {
    fn entry(args: &BTreeMap<Var, u8>, sp: Var, gp: Var) -> Self {
        let mut state = Self {
            regs: Default::default(),
            slots: BTreeMap::new(),
            ranges: BTreeMap::new(),
            nonzero: BTreeSet::new(),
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
            self.ranges.remove(&r);
            self.regs[usize::from(r)] = word;
        }
    }

    fn merge(&mut self, other: &Self) {
        for r in 1..32 {
            let range = self.constant_range(r).zip(other.constant_range(r));
            if self.reg(r) != other.reg(r) {
                self.set(r, None);
            }
            self.ranges.remove(&r);
            if let Some(((a, b), (c, d))) = range {
                let merged = (a.min(c), b.max(d));
                if self.constant_range(r) != Some(merged) {
                    self.ranges.insert(r, merged);
                }
            }
        }
        self.slots.retain(|k, v| other.slots.get(k) == Some(v));
        self.nonzero.retain(|v| other.nonzero.contains(v));
    }

    fn constant_range(&self, r: u8) -> Option<(i128, i128)> {
        self.reg(r)
            .and_then(Lin::as_const)
            .map(|value| value.rem_euclid(WORD_LIMIT))
            .map(|value| (value, value))
            .or_else(|| self.ranges.get(&r).copied())
    }

    fn address(&self, r: u8, offset: i32) -> Option<Lin> {
        self.reg(r)?.add_const(i128::from(offset))
    }

    fn refine_branch(&mut self, effect: Effect, taken: bool) {
        if let Some(var) = self.null_test(effect)
            && matches!(effect, Effect::Branch(BrOp::Bne, ..)) == taken
        {
            self.nonzero.insert(var);
        }
        // The selected edge implies left + delta <= right in unsigned order.
        let (left, right, delta) = match (effect, taken) {
            (Effect::Branch(BrOp::Bltu, a, b, _), true)
            | (Effect::Branch(BrOp::Bgeu, a, b, _), false) => (a, b, 1),
            (Effect::Branch(BrOp::Bgeu, a, b, _), true)
            | (Effect::Branch(BrOp::Bltu, a, b, _), false) => (b, a, 0),
            _ => return,
        };
        let (lo_left, hi_left) = self.constant_range(left).unwrap_or((0, WORD_LIMIT - 1));
        let (lo_right, hi_right) = self.constant_range(right).unwrap_or((0, WORD_LIMIT - 1));
        let upper = hi_left.min(hi_right - delta);
        let lower = lo_right.max(lo_left + delta);
        if left != right && lo_left <= upper && lower <= hi_right {
            if upper < hi_left {
                self.ranges.insert(left, (lo_left, upper));
            }
            if lower > lo_right {
                self.ranges.insert(right, (lower, hi_right));
            }
        }
    }

    fn null_test(&self, effect: Effect) -> Option<Var> {
        let Effect::Branch(BrOp::Beq | BrOp::Bne, a, b, _) = effect else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(value, zero)| {
            if self.reg(zero).and_then(Lin::as_const) == Some(0) {
                self.reg(value).and_then(Lin::as_var)
            } else {
                None
            }
        })
    }

    fn access_range(&self, access: Access) -> Option<(i128, i128)> {
        let (low, high) = self.constant_range(access.base)?;
        let offset = i128::from(access.offset);
        let low = low + offset;
        let high = high + offset + access.width;
        (0 <= low && high <= WORD_LIMIT).then_some((low, high))
    }

    fn form_range(&self, form: Form) -> Option<(i128, i128)> {
        let (low, high) = match form {
            Form::Addi(r, n) => {
                let (low, high) = self.constant_range(r)?;
                (low + i128::from(n), high + i128::from(n))
            }
            Form::Add(a, b) => {
                let (a_low, a_high) = self.constant_range(a)?;
                let (b_low, b_high) = self.constant_range(b)?;
                (a_low + b_low, a_high + b_high)
            }
            Form::Slli(r, n) => {
                let (low, high) = self.constant_range(r)?;
                (low << n, high << n)
            }
            _ => return None,
        };
        (0 <= low && high < WORD_LIMIT).then_some((low, high))
    }

    fn form(&self, form: Form) -> Option<Lin> {
        let constant = |r| Some(self.reg(r)?.as_const()?.rem_euclid(WORD_LIMIT));
        match form {
            Form::Const(value) => Some(Lin::konst(value.into())),
            Form::Addi(r, n) => self.address(r, n),
            Form::Add(a, b) => self.reg(a)?.add(self.reg(b)?),
            Form::Sub(a, b) => self.reg(a)?.sub(self.reg(b)?),
            Form::Slli(r, n) => match constant(r) {
                Some(c) => Some(Lin::konst(i128::from((c as u32) << n))),
                None => self.reg(r)?.scale(1 << n),
            },
            Form::Sll(r, n) => self.reg(r)?.scale(1 << (constant(n)? & 31)),
            Form::Mul(a, b) => match (constant(a), constant(b)) {
                (Some(n), _) => self.reg(b)?.scale(n as u32 as i32 as i128),
                (_, Some(n)) => self.reg(a)?.scale(n as u32 as i32 as i128),
                _ => None,
            },
            Form::Xori(r, n) => Some(Lin::konst(constant(r)? ^ i128::from(n as u32))),
            Form::Andi(r, n) => Some(Lin::konst(constant(r)? & i128::from(n as u32))),
            Form::And(a, b) => Some(Lin::konst(constant(a)? & constant(b)?)),
            Form::Or(a, b) => Some(Lin::konst(constant(a)? | constant(b)?)),
            Form::Sltiu(r, n) => Some(Lin::konst(i128::from(constant(r)? < i128::from(n as u32)))),
            Form::Srli(r, n) => Some(Lin::konst(constant(r)? >> n)),
            Form::Srl(r, n) => Some(Lin::konst(constant(r)? >> (constant(n)? & 31))),
            _ => None,
        }
    }

    fn step(&mut self, node: &Node, sp: Var, fields: &Fields) {
        match node.effect {
            Effect::Write(rd, f) => {
                let range = self.form_range(f);
                self.set(rd, self.form(f));
                if rd != 0
                    && let Some(range) = range
                    && self.constant_range(rd) != Some(range)
                {
                    self.ranges.insert(rd, range);
                }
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

fn data_objects(elf: &[u8], rom: bool) -> Vec<DataObject> {
    use super::rom::{DATA, HEAP_END, MASK};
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
                || (!rom && section.flags & SHF_ALLOC == 0)
                || section.flags & SHF_EXECINSTR != 0
                || !(section.addr <= s.value && end <= section.addr + section.size)
            {
                return None;
            }
            let writable = if rom {
                let inside = |r: std::ops::Range<u32>| {
                    u64::from(r.start) <= s.value && end <= u64::from(r.end)
                };
                if inside(DATA) {
                    s.value >= u64::from(HEAP_END)
                } else if inside(MASK) {
                    false
                } else {
                    return None;
                }
            } else {
                section.flags & SHF_WRITE != 0
            };
            Some(DataObject {
                name: s.name.clone(),
                start: s.value.into(),
                end: end.into(),
                writable,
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
    entry: &'a State,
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
            extended = self
                .graph
                .walk_with_fields(self.entry, self.sp, self.loop_spec, &fields);
            &extended
        };
        let mut contract = Contract::default();
        let field_vars: BTreeSet<_> = fields.values().copied().collect();
        let mut used_fields = BTreeSet::new();
        let mut null_tests = BTreeSet::new();
        let mut unguarded = BTreeSet::new();
        for (i, (node, state)) in self.graph.nodes.iter().zip(&flow.at).enumerate() {
            let Some(state) = state else { continue };
            null_tests.extend(state.null_test(node.effect));
            let Some(access) = node.access() else {
                continue;
            };
            // Use a bounded address only when the whole access fits one ELF
            // object. A numeric interval alone grants no RAM or MMIO permission.
            if self.graph.back_edges.is_empty()
                && let Some((low, high)) = state.access_range(access)
                && self.add_global_range(&mut contract.globals, low, high, access.write)
            {
                continue;
            }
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
            if let Some(offset) = offset_of(&address, self.gp) {
                let Some(gp) = self.gp_addr else { continue };
                address = Lin::konst((i128::from(gp) + offset).rem_euclid(WORD_LIMIT));
                contract.needs_gp = true;
            }
            if let Some(constant) = address.as_const() {
                if stride == 0 {
                    self.add_global(
                        &mut contract.globals,
                        constant.rem_euclid(WORD_LIMIT),
                        access,
                    );
                } else if let Some((low, high)) = loop_spec.and_then(Loop::access_bounds)
                    && let Some((low, high)) =
                        access_interval(constant, stride, low, high, access.width)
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
            if !state.nonzero.contains(&base) {
                unguarded.insert(base);
            }
            if field_vars.contains(&base) {
                used_fields.insert(base);
            }
        }
        for (&base, range) in &mut contract.borrows {
            if null_tests.contains(&base) {
                // Even an empty capability must have a valid start at NULL.
                if with_fields
                    || !self.graph.back_edges.is_empty()
                    || unguarded.contains(&base)
                    || range.low.is_some_and(|low| low < 0)
                {
                    return None;
                }
                let arg = self.args[&base] - 10;
                range.nullable_size = Some(names.fresh(&format!("size{arg}")));
            }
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

impl Memory<'_> {
    fn render(
        &self,
        function: &str,
        contract: &Contract,
        names: &Names,
        typed_joins: bool,
    ) -> String {
        let Self {
            graph,
            flow,
            args,
            loop_spec,
            gp,
            gp_addr,
            ..
        } = *self;
        let mut vars = BTreeSet::new();
        let bound = loop_spec.and_then(|spec| spec.high.as_var());
        vars.extend(bound);
        for (&base, range) in &contract.borrows {
            vars.insert(base);
            vars.extend(range.fields.values().copied());
            vars.extend(range.nullable_size);
        }
        let mut affine = Vec::new();
        let mut needs_gp = contract.needs_gp;
        if let Some(spec) = loop_spec {
            for (&r, expr) in &spec.affine {
                let uses_gp = expr.terms.contains_key(&gp);
                if !expr
                    .vars()
                    .all(|v| v == spec.iteration || v == gp || args.contains_key(&v))
                {
                    continue;
                }
                let expr = if uses_gp {
                    let Some(addr) = gp_addr else { continue };
                    let Some(resolved) = expr.subst(gp, &Lin::konst(i128::from(addr))) else {
                        continue;
                    };
                    needs_gp = true;
                    resolved
                } else {
                    expr.clone()
                };
                vars.extend(expr.vars().filter(|&v| v != spec.iteration));
                affine.push((r, expr));
            }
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
        if needs_gp {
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
        for (global, &write) in &contract.globals {
            writeln!(out, "#:   global {global} {}", mode(write)).unwrap();
        }
        let mut borrows = Vec::new();
        for (&base, range) in &contract.borrows {
            let Some(low) = range.low else { continue };
            let start = Lin::var(base).add_const(low).unwrap();
            let size = range.length(low);
            let alignment = range.alignment.map(|(width, offset)| {
                let expr = Lin::var(base).add_const(offset).unwrap();
                format!("{width} | ({})", expr.display(names))
            });
            let cap_size = if let Some(v) = range.nullable_size {
                let v = names.name(v);
                let base = names.name(base);
                let size = size.display(names);
                let aligned = alignment
                    .as_ref()
                    .map_or(String::new(), |fact| format!(" ∧ {fact}"));
                facts.push(format!(
                    "({base} = 0 ∧ {v} = 0) ∨ ({base} ≠ 0 ∧ {v} = {size}{aligned})"
                ));
                v.to_owned()
            } else {
                facts.extend(alignment);
                size.display(names).to_string()
            };
            let mut cap = format!(
                "{} ↦ bytes[{}] {}",
                start.display(names),
                cap_size,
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
        }
        if !borrows.is_empty() {
            writeln!(out, "#:   borrow {}", borrows.join(", ")).unwrap();
        }
        if !facts.is_empty() {
            writeln!(out, "#:   where {}", facts.join(", ")).unwrap();
        }
        for (i, node) in graph.nodes.iter().enumerate() {
            if let Some(spec) = loop_spec.filter(|spec| spec.head == i) {
                let high = spec.high.display(names);
                let counter = Reg(spec.counter);
                let var = names.name(spec.iteration);
                let low = spec.low;
                let (compare_low, compare_high, measure) = if spec.down {
                    let compare_low = if spec.top_test { "<=" } else { "<" };
                    (compare_low, "<=", format!("{var} - {low}"))
                } else {
                    let compare_high = if spec.top_test { "<=" } else { "<" };
                    ("<=", compare_high, format!("{high} - {var}"))
                };
                let mut regs = format!("{counter}: int({var})");
                for (r, expr) in &affine {
                    write!(regs, ", {}: int({})", Reg(*r), expr.display(names)).unwrap();
                }
                writeln!(
                    out,
                    "[at .L{function}_{:x}]\n#: inv [{var}] {regs} where {low} {compare_low} {var} {compare_high} {high} decreases {measure}",
                    node.offset,
                )
                .unwrap();
            } else if flow.incoming[i] > 1 {
                write!(out, "[at .L{function}_{:x}]\n#: join", node.offset).unwrap();
                if typed_joins && let Some(state) = &flow.at[i] {
                    let mut vars = Vec::new();
                    let mut regs = Vec::new();
                    let mut facts = Vec::new();
                    for (&r, &(low, high)) in &state.ranges {
                        if low == high {
                            regs.push(format!("{}: int({low})", Reg(r)));
                        } else if (low, high) != (0, WORD_LIMIT - 1) {
                            let v = format!("j{i}r{r}");
                            regs.push(format!("{}: int({v})", Reg(r)));
                            facts.push(format!("{low} <= {v} <= {high}"));
                            vars.push(v);
                        }
                    }
                    if !vars.is_empty() {
                        write!(out, " [{}]", vars.join(", ")).unwrap();
                    }
                    if !regs.is_empty() {
                        write!(out, " {}", regs.join(", ")).unwrap();
                    }
                    if !facts.is_empty() {
                        write!(out, " where {}", facts.join(", ")).unwrap();
                    }
                }
                out.push('\n');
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
    nullable_size: Option<Var>,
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
            if let Some((low, high)) = spec.access_bounds() {
                let (low, high) = access_interval(offset, stride, low, high, access.width)?;
                (low, Some(high))
            } else {
                if stride < 0 || spec.low != 0 || (spec.down && stride != access.width) {
                    return None;
                }
                let bound = spec.high.as_var()?;
                let start = if spec.down {
                    offset.checked_add(stride)?
                } else {
                    offset
                };
                let end = start.checked_add(access.width)?.checked_sub(stride)?;
                self.dynamic_high = Some(match self.dynamic_high {
                    Some((old_bound, old_stride, old_end))
                        if (old_bound, old_stride) == (bound, stride) =>
                    {
                        (bound, stride, old_end.max(end))
                    }
                    None => (bound, stride, end),
                    _ => return None,
                });
                (start, None)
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
