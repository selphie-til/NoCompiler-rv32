//! Static SCCs and first failures are planning data, never proof inputs.
use super::*;

pub(super) fn cycles(nodes: &[Node]) -> Vec<Vec<String>> {
    let mut names = BTreeMap::new();
    for (i, n) in nodes.iter().enumerate() {
        for name in std::iter::once(&n.name).chain(&n.aliases) {
            names
                .entry(name)
                .and_modify(|v| {
                    if *v != Some(i) {
                        *v = None
                    }
                })
                .or_insert(Some(i));
        }
    }
    let edges: Vec<Vec<_>> = nodes
        .iter()
        .map(|n| {
            n.deps
                .iter()
                .filter_map(|d| names.get(d).copied().flatten())
                .collect()
        })
        .collect();
    let mut rev = vec![vec![]; nodes.len()];
    for (i, deps) in edges.iter().enumerate() {
        for &j in deps {
            rev[j].push(i);
        }
    }
    // Explicit stacks also work for long chains in large user images.
    let mut seen = vec![false; nodes.len()];
    let mut order = Vec::new();
    for i in 0..nodes.len() {
        let mut stack = vec![(i, false)];
        while let Some((j, exit)) = stack.pop() {
            if exit {
                order.push(j);
            } else if !std::mem::replace(&mut seen[j], true) {
                stack.push((j, true));
                stack.extend(edges[j].iter().map(|&k| (k, false)));
            }
        }
    }
    let mut groups = Vec::new();
    for i in order.into_iter().rev() {
        let mut stack = vec![i];
        let mut members = vec![];
        while let Some(j) = stack.pop() {
            if std::mem::replace(&mut seen[j], false) {
                members.push(nodes[j].name.clone());
                stack.extend(&rev[j]);
            }
        }
        if members.len() > 1 || edges[i].contains(&i) {
            members.sort();
            groups.push(members);
        }
    }
    groups.sort();
    groups
}

pub(super) fn rejection(name: &str, r: &rv32::check::Reject) -> Value {
    json!({"member":name,"rule":r.rule.as_str(),"offset":r.offset,"message":r.msg})
}

pub(super) fn summary(rows: &[Value]) -> Value {
    let mut rules = BTreeMap::new();
    let mut members = BTreeMap::new();
    for row in rows {
        if let Some(rule) = row["blocker"]["rule"].as_str() {
            *rules.entry(rule).or_insert(0usize) += 1;
            if let Some(n) = row["blocker"]["member"].as_str().filter(|n| !n.is_empty()) {
                *members.entry(n).or_insert(0usize) += 1;
            }
        }
    }
    json!({"rules":rules,"first_blocking_member":members})
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn components_exclude_inbound_and_outbound_dependencies() {
        let node = |name: &str, deps: &[&str]| Node {
            name: name.into(),
            entry: 0,
            aliases: vec![],
            deps: deps.iter().map(|n| n.to_string()).collect(),
            issue: None,
        };
        let nodes = [
            node("root", &["a"]),
            node("a", &["b"]),
            node("b", &["a", "leaf"]),
            node("leaf", &[]),
            node("self", &["self"]),
        ];
        assert_eq!(cycles(&nodes), vec![vec!["a", "b"], vec!["self"]]);
    }
}
