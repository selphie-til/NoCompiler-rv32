//! Direct, stack-neutral mutual tail recursion. Treat the adjacent bodies
//! as one loop, with a separate checked entry for each exported function.
use super::{
    Code,
    ann::Ann,
    check::{self, Effect, KEPT},
};

pub(super) fn component(
    codes: &[Code],
    names: &[String],
    anns: &[Ann],
    cycle: &[usize],
) -> Option<Code> {
    if codes.len() < 2 || cycle.len() != codes.len() + 1 {
        return None;
    }
    let mut parts = Vec::new();
    for ((c, n), a) in codes.iter().zip(names).zip(anns) {
        if !a.blocks.is_empty()
            || !a.targets.is_empty()
            || a.header.len() != 1
            || !a.header[0].text.split_whitespace().eq([
                "partial",
                "fn",
                n.as_str(),
                "[]",
                "stack",
                "0",
            ])
        {
            return None;
        }
        let mut k = 0;
        while k < c.halves.len() {
            let d = check::fetch(c, k)?;
            let next = k + usize::from(d.len) / 2;
            let fallthrough = match check::effect(&d.instr) {
                Effect::Jump(off) => {
                    let dest = c.base.wrapping_add(2 * k as u32).wrapping_add_signed(off);
                    if !codes.iter().any(|m| m.base == dest) {
                        return None;
                    }
                    false
                }
                Effect::Ret => false,
                Effect::Branch(_, _, _, off) => {
                    check::target_of(c.base, c.halves.len(), k, off)?;
                    true
                }
                Effect::Write(rd, _) | Effect::Auipc(rd, _) if !KEPT.contains(&rd) => true,
                _ => return None,
            };
            if next > c.halves.len() || (fallthrough && next == c.halves.len()) {
                return None;
            }
            k = next;
        }
        parts.push(c);
    }
    parts.sort_by_key(|c| c.base);
    let mut body = Code {
        base: parts[0].base,
        halves: vec![],
    };
    for c in parts {
        if u64::from(body.base) + 2 * body.halves.len() as u64 != u64::from(c.base) {
            return None;
        }
        body.halves.extend_from_slice(&c.halves);
    }
    Some(body)
}

/// Rebase the first diagnostic from the combined code to its containing ELF symbol.
pub(super) fn failure(
    body: &Code,
    codes: &[Code],
    names: &[String],
    rejects: Vec<check::Reject>,
) -> super::SetError {
    let mut first = rejects.into_iter().next().expect("rejected component");
    let off = first.offset.unwrap_or(0);
    let addr = body.base.wrapping_add(off);
    let i = codes
        .iter()
        .position(|c| addr.wrapping_sub(c.base) < 2 * c.halves.len() as u32)
        .unwrap_or(0);
    if first.offset.is_some() {
        first.offset = Some(addr.wrapping_sub(codes[i].base));
    }
    if first.rule == check::Rule::Annotation {
        first.msg="the tail component needs additional control-flow annotations, which are unsupported for mutual recursion".into();
    }
    (
        names[i].clone(),
        super::Failure::Record {
            entry: codes[i].base,
            rejects: vec![first],
        },
    )
}
