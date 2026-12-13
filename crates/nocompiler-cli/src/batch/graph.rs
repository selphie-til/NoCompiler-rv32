//! Static dependencies for RV32 batch checking.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use nocompiler_rv::rv32_elf::{self, Code};
use nocompiler_typed::rv32::{self, ROM_PREFIX, check::ROM, rom::Rom};

#[derive(Clone, Debug)]
pub(super) struct Node {
    pub name: String,
    pub entry: u32,
    pub aliases: Vec<String>,
    pub deps: Vec<String>,
    pub issue: Option<String>,
}

type Symbols = BTreeMap<u32, Vec<(Reverse<u32>, String)>>;
type Member = (Node, Option<Code>);

fn symbols(elf: &[u8]) -> Result<Symbols, String> {
    let mut entries: Symbols = BTreeMap::new();
    for (entry, size, name) in rv32_elf::function_symbols(elf)? {
        entries
            .entry(entry)
            .or_default()
            .push((Reverse(size), name));
    }
    for candidates in entries.values_mut() {
        candidates.sort_unstable();
        candidates.dedup();
    }
    Ok(entries)
}

fn member(elf: &[u8], entry: u32, candidates: &[(Reverse<u32>, String)], prefix: &str) -> Member {
    let mut node = Node {
        name: format!("{prefix}{}", candidates[0].1),
        entry,
        aliases: Vec::new(),
        deps: Vec::new(),
        issue: None,
    };
    let mut code = None;
    // Prefer a usable symbol that covers the largest body at this entry.
    for (_, name) in candidates {
        let result = rv32_elf::function(elf, name).and_then(|code| {
            if code.base == entry {
                Ok(code)
            } else {
                Err(format!("function `{name}` resolves to {:#010x}", code.base))
            }
        });
        match result {
            Ok(found) => {
                node.name = format!("{prefix}{name}");
                node.issue = None;
                code = Some(found);
                break;
            }
            Err(error) => {
                node.issue.get_or_insert(error);
            }
        }
    }
    let aliases: BTreeSet<_> = candidates
        .iter()
        .map(|(_, name)| format!("{prefix}{name}"))
        .filter(|name| name != &node.name)
        .collect();
    node.aliases = aliases.into_iter().collect();
    (node, code)
}

struct RomIndex {
    image: Rom,
    symbols: Symbols,
    resets: Vec<u32>,
    targets: BTreeMap<u32, Result<u32, String>>,
    entries: BTreeMap<u32, usize>,
}

impl RomIndex {
    fn new(bytes: &[u8]) -> Result<Self, String> {
        let symbols = symbols(bytes).map_err(|e| format!("ROM ELF: {e}"))?;
        let image = Rom {
            path: "ROM ELF".into(),
            bytes: bytes.to_vec(),
        };
        Ok(Self {
            resets: image.noreturn(),
            image,
            symbols,
            targets: BTreeMap::new(),
            entries: BTreeMap::new(),
        })
    }

    fn resolve(&mut self, target: u32, members: &mut Vec<Member>) -> Result<usize, String> {
        let entry = *self
            .targets
            .entry(target)
            .or_insert_with(|| {
                let entry = if self.symbols.contains_key(&target) {
                    target
                } else {
                    let stub = rv32_elf::stub(&self.image.bytes, target)
                        .map_err(|e| format!("no ROM function at this entry ({e})"))?;
                    if !self.symbols.contains_key(&stub.target) {
                        return Err(format!(
                            "ROM stub `{}` has no function at {:#010x}",
                            stub.name, stub.target
                        ));
                    }
                    stub.target
                };
                if self.resets.contains(&target) || self.resets.contains(&entry) {
                    return Err(format!("the ROM function at {entry:#010x} resets the chip"));
                }
                Ok(entry)
            })
            .as_ref()
            .map_err(Clone::clone)?;
        Ok(*self.entries.entry(entry).or_insert_with(|| {
            let index = members.len();
            members.push(member(
                &self.image.bytes,
                entry,
                &self.symbols[&entry],
                ROM_PREFIX,
            ));
            index
        }))
    }
}

/// List every distinct firmware function entry and discover the ROM implementations it needs.
pub(super) fn discover(elf: &[u8], rom: Option<&[u8]>, all_rom: bool) -> Result<Vec<Node>, String> {
    let symbols = symbols(elf).map_err(|e| format!("firmware ELF: {e}"))?;
    if symbols
        .values()
        .flatten()
        .any(|(_, n)| n.starts_with(ROM_PREFIX))
    {
        return Err("firmware symbol collides with reserved rom: prefix".into());
    }
    let stops: BTreeMap<_, _> = rv32::stop_table(elf)
        .map_err(|err| match err {
            rv32::Failure::Elf(error) | rv32::Failure::Set(error) => error,
            other => format!("cannot determine firmware stops: {other:?}"),
        })?
        .into_iter()
        .collect();
    let mut rom = rom.map(RomIndex::new).transpose()?;
    let mut members = Vec::new();
    let mut firmware = BTreeMap::new();
    for (entry, candidates) in symbols {
        firmware.insert(entry, members.len());
        let (mut node, mut code) = member(elf, entry, &candidates, "");
        if let Some(stop) = stops.get(&entry) {
            node.issue = Some(format!("`{stop}` is a firmware stop"));
            code = None;
        }
        members.push((node, code));
    }

    // A typed indirect call can reach an implementation absent from the static graph.
    if all_rom && let Some(index) = &mut rom {
        for addr in index.symbols.keys().copied().collect::<Vec<_>>() {
            if !index.resets.contains(&addr) {
                index.resolve(addr, &mut members)?;
            }
        }
    }
    // Resolving calls can append members, so walk the growing list by index.
    for index in 0.. {
        let Some((node, code)) = members.get_mut(index) else {
            break;
        };
        let Some(code) = code.take() else { continue };
        let targets = match &rom {
            Some(rom) if index >= firmware.len() => rv32::rom_call_targets(&code, &rom.image),
            _ => Ok(rv32::call_targets(&code)),
        };
        let targets = match targets {
            Ok(targets) => targets,
            Err(e) => {
                node.issue = Some(e);
                continue;
            }
        };
        let mut deps = BTreeSet::new();
        let mut issues = Vec::new();
        for target in targets {
            if stops.contains_key(&target) {
                continue;
            }
            let callee = if let Some(&callee) = firmware.get(&target) {
                Ok(callee)
            } else if ROM.contains(&target) {
                match &mut rom {
                    Some(rom) => rom.resolve(target, &mut members),
                    None => Err("supply the ROM image with --rom".into()),
                }
            } else {
                Err("no function symbol at this entry".into())
            };
            match callee {
                Ok(callee) => {
                    deps.insert(members[callee].0.name.clone());
                }
                Err(e) => issues.push(format!("call to {target:#010x}: {e}")),
            }
        }
        let node = &mut members[index].0;
        node.deps = deps.into_iter().collect();
        if !issues.is_empty() {
            node.issue = Some(issues.join("; "));
        }
    }
    Ok(members.into_iter().map(|(node, _)| node).collect())
}

/// The canonical names of the functions needed for `root`, with the root first.
pub(super) fn closure(nodes: &[Node], root: &str) -> Result<Vec<String>, String> {
    let mut names = BTreeMap::new();
    for (index, node) in nodes.iter().enumerate() {
        for name in std::iter::once(&node.name).chain(&node.aliases) {
            names
                .entry(name.as_str())
                .and_modify(|found| {
                    if *found != Some(index) {
                        *found = None;
                    }
                })
                .or_insert(Some(index));
        }
    }
    let resolve = |name: &str| match names.get(name) {
        Some(Some(index)) => Ok(*index),
        Some(None) => Err(format!("function `{name}` has more than one entry")),
        None => Err(format!("unknown function `{name}`")),
    };

    let mut order = Vec::new();
    let mut path = Vec::new();
    let mut active = vec![false; nodes.len()];
    let mut done = vec![false; nodes.len()];
    let mut next = Some(resolve(root)?);
    loop {
        if let Some(index) = next.take() {
            let node = &nodes[index];
            if active[index] {
                let cycle = path
                    .iter()
                    .map(|&(i, _)| i)
                    .skip_while(|&i| i != index)
                    .chain(std::iter::once(index))
                    .map(|i| nodes[i].name.as_str())
                    .collect::<Vec<_>>()
                    .join(" -> ");
                return Err(format!("call cycle: {cycle}"));
            }
            if !done[index] {
                if let Some(issue) = &node.issue {
                    return Err(format!("{}: {issue}", node.name));
                }
                order.push(node.name.clone());
                active[index] = true;
                path.push((index, node.deps.iter()));
            }
        }

        let Some((index, deps)) = path.last_mut() else {
            return Ok(order);
        };
        if let Some(dep) = deps.next() {
            next = Some(resolve(dep).map_err(|e| format!("{}: {e}", nodes[*index].name))?);
        } else {
            active[*index] = false;
            done[*index] = true;
            path.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn fixture(name: &str) -> Vec<u8> {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/rv32/fixtures");
        std::fs::read(path.join(name)).unwrap()
    }

    fn named<'a>(nodes: &'a [Node], name: &str) -> &'a Node {
        nodes
            .iter()
            .find(|n| n.name == name || n.aliases.iter().any(|a| a == name))
            .unwrap_or_else(|| panic!("no node for {name}"))
    }

    fn node(name: &str, aliases: &[&str], deps: &[&str]) -> Node {
        Node {
            name: name.into(),
            entry: 0,
            aliases: aliases.iter().map(|name| (*name).into()).collect(),
            deps: deps.iter().map(|name| (*name).into()).collect(),
            issue: None,
        }
    }

    #[test]
    fn firmware_entries_group_aliases_and_find_immediate_dependencies() {
        let elf = fixture("esp32c61.elf");
        let nodes = discover(&elf, None, false).unwrap();
        assert_eq!(nodes.len(), 851);
        let entries: BTreeSet<_> = nodes.iter().map(|n| n.entry).collect();
        assert_eq!(entries.len(), nodes.len());
        for (entry, _, name) in rv32_elf::function_symbols(&elf).unwrap() {
            let node = nodes.iter().find(|n| n.entry == entry).unwrap();
            assert!(
                node.name == name || node.aliases.contains(&name),
                "{node:?}"
            );
        }
        let root = named(&nodes, "realtime_getres");
        let callee = named(&nodes, "esp_system_get_time_resolution");
        assert_eq!(root.deps, [callee.name.as_str()]);
        assert!(callee.deps.is_empty());
        assert_eq!(
            closure(&nodes, "realtime_getres").unwrap(),
            [root.name.as_str(), callee.name.as_str()]
        );
        let caller = named(&nodes, "esp_efuse_check_errors");
        let target = named(&nodes, "esp_efuse_utility_check_errors");
        assert_eq!(caller.deps, [target.name.as_str()]);
        let root = named(&nodes, "mmu_hal_pages_to_bytes");
        assert_eq!(closure(&nodes, &root.name).unwrap(), [root.name.as_str()]);
        assert!(closure(&nodes, "abort").unwrap_err().contains("stop"));
        assert!(
            closure(&nodes, "rtc_dig_clk8m_enable")
                .unwrap_err()
                .contains("--rom")
        );
    }

    #[test]
    fn rom_stub_resolves_to_its_implementation() {
        let elf = fixture("esp32c61.elf");
        let rom = fixture("esp32c61_rev100_rom.elf");
        let nodes = discover(&elf, Some(&rom), false).unwrap();
        let root = named(&nodes, "rtc_dig_clk8m_enable");
        let callee = named(&nodes, "rom:ets_delay_us");
        assert_eq!(callee.entry, 0x4001_bf70);
        assert_eq!(root.deps, [callee.name.as_str()]);
        assert_eq!(
            closure(&nodes, &root.name).unwrap(),
            [root.name.as_str(), callee.name.as_str()]
        );
        let framed = named(&nodes, "rom:uart_serial_tx_one_char");
        assert_eq!(
            framed.deps,
            ["rom:uart_hal_get_txfifo_count", "rom:uart_hal_write_fifo"]
        );
        let referenced: BTreeSet<_> = nodes.iter().flat_map(|n| &n.deps).collect();
        for rom_node in &nodes[851..] {
            assert!(rom_node.name.starts_with(ROM_PREFIX));
            assert!(referenced.contains(&rom_node.name));
            assert!(!rom_node.name.starts_with("rom:__call_"));
        }
    }

    #[test]
    fn closure_deduplicates_shared_dependencies_and_uses_canonical_names() {
        let nodes = [
            node("root", &["alias"], &["left", "right"]),
            node("left", &[], &["shared"]),
            node("right", &[], &["other_shared"]),
            node("shared", &["other_shared"], &[]),
            node("unrelated", &[], &["unrelated"]),
        ];
        assert_eq!(
            closure(&nodes, "alias").unwrap(),
            ["root", "left", "shared", "right"]
        );
    }

    #[test]
    fn closure_reports_cycles_unresolved_names_and_member_issues() {
        let root = node("root", &[], &["child"]);
        let child = node("child", &[], &["root"]);
        assert_eq!(
            closure(&[root.clone(), child], "root").unwrap_err(),
            "call cycle: root -> child -> root"
        );
        assert_eq!(
            closure(std::slice::from_ref(&root), "root").unwrap_err(),
            "root: unknown function `child`"
        );
        let child = Node {
            issue: Some("no function symbol at this entry".into()),
            ..node("child", &[], &[])
        };
        assert_eq!(
            closure(&[root.clone(), child.clone()], "root").unwrap_err(),
            "child: no function symbol at this entry"
        );
        assert_eq!(
            closure(&[root, child, node("other", &["child"], &[])], "root").unwrap_err(),
            "root: function `child` has more than one entry"
        );
    }
}
