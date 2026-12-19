//! RV32 batch driver. Discovery and inference propose inputs only. The existing
//! check_set_rom and safe prove paths remain the two authorities for results.
#[path = "batch/analysis.rs"]
mod analysis;
#[path = "batch/backward.rs"]
mod backward;
#[path = "batch/graph.rs"]
mod graph;
#[path = "batch/proofs.rs"]
mod proofs;
#[path = "batch/report.rs"]
mod report;

use graph::Node;
use nocompiler_typed::rv32::{self, rom::Rom};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

#[derive(clap::Args)]
#[command(group(clap::ArgGroup::new("source").required(true).multiple(true).args(["infer","ann_dir"])))]
pub struct Args {
    /// Linked RV32 firmware ELF.
    elf: PathBuf,
    /// Use the pinned ESP32-C61 ROM.
    #[arg(long)]
    rom: Option<String>,
    /// Select a root by name (repeatable). Defaults to every firmware entry.
    #[arg(long)]
    function: Vec<String>,
    /// Select only the pinned ROM implementation entries as roots.
    #[arg(long, requires = "rom", conflicts_with = "function")]
    rom_roots: bool,
    /// Synthesize missing annotations and resolve uniquely typed indirect calls.
    #[arg(long)]
    infer: bool,
    /// Directory of NAME.ann contracts. Supplied signatures take precedence.
    #[arg(long)]
    ann_dir: Option<PathBuf>,
    /// Per-root contract family, ROOT=SUFFIX. Prefer NAME.SUFFIX.ann in this closure.
    #[arg(long, requires="ann_dir",value_parser=variant)]
    variant: Vec<(String, String)>,
    /// Recheck proposed block repairs from a JSON object mapping names to annotations.
    #[arg(long)]
    repairs: Option<PathBuf>,
    /// Request Lean kernel proofs. Without this flag, only check types.
    #[arg(long)]
    prove: bool,
    /// Maximum simultaneous proof processes.
    #[arg(long, default_value_t=1, value_parser=clap::value_parser!(u32).range(1..=64))]
    jobs: u32,
    /// Target number of functions per proof. A single closure is never split.
    #[arg(long, default_value_t=10, value_parser=clap::value_parser!(u32).range(1..=256))]
    batch_size: u32,
    /// Memory per proof, in GiB (e.g. 4G).
    #[arg(long, default_value="4G",value_parser=memory)]
    mem: String,
    /// Seconds per proof.
    #[arg(long, default_value_t=180, value_parser=clap::value_parser!(u32).range(1..))]
    timeout: u32,
    /// Write a new HTML report (.html) or JSON file. Default: JSON on stdout.
    #[arg(long)]
    report: Option<PathBuf>,
    /// Also write a new interactive HTML report alongside the JSON output.
    #[arg(long)]
    html: Option<PathBuf>,
    /// Compare to a prior JSON report. Prior verdicts never authorize a proof.
    #[arg(long)]
    previous: Option<PathBuf>,
    /// Skip unchanged prior proof inputs after Rust rechecking. Skips are never marked proved.
    #[arg(long, requires_all=["previous","prove"])]
    changed_only: bool,
}

fn variant(s: &str) -> Result<(String, String)> {
    let (root, family) = s.split_once('=').ok_or("expected ROOT=SUFFIX")?;
    if root.is_empty()
        || family.is_empty()
        || family.split('.').any(|part| {
            part.is_empty()
                || !part
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"_-".contains(&c))
        })
    {
        return Err("invalid variant".into());
    }
    Ok((root.into(), family.into()))
}
fn memory(s: &str) -> Result<String> {
    if s.strip_suffix('G')
        .and_then(|v| v.parse::<u32>().ok())
        .is_some_and(|v| (1..=4096).contains(&v))
    {
        Ok(s.into())
    } else {
        Err("expected 1G through 4096G".into())
    }
}
type Contracts = BTreeMap<String, String>;
type Result<T> = std::result::Result<T, String>;
#[derive(Clone)]
struct Candidates {
    texts: Vec<String>,
    supplied: Option<PathBuf>,
    field: Option<String>,
}
type Catalog = std::sync::Mutex<BTreeMap<(String, String), Candidates>>;
struct Input<'a> {
    catalog: Catalog,
    args: &'a Args,
    elf: &'a [u8],
    rom: Option<&'a Rom>,
    nodes: Vec<Node>,
    repairs: Contracts,
}
fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}
fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn repaired(name: &str, before: &str, after: &str) -> Result<()> {
    let parse = |s: &str| rv32::ann::parse(s, rv32::bare_name(name)).map_err(|e| e.msg);
    let (a, b) = (parse(before)?, parse(after)?);
    if a.header
        .iter()
        .map(|h| &h.text)
        .ne(b.header.iter().map(|h| &h.text))
        || a.targets
            .iter()
            .any(|(k, v)| b.targets.get(k).is_none_or(|other| other.text != v.text))
    {
        return Err(format!("{name}: repair changed signature or targets"));
    }
    Ok(())
}
impl Input<'_> {
    fn family(&self, root: &str) -> String {
        self.args
            .variant
            .iter()
            .find(|(n, _)| n == root)
            .map(|(_, s)| s.clone())
            .unwrap_or_default()
    }
    fn candidates(&self, root: &str, name: &str) -> Result<Vec<String>> {
        let key = (self.family(root), name.to_owned());
        let mut catalog = self.catalog.lock().unwrap();
        if !catalog.contains_key(&key) {
            catalog.insert(key.clone(), self.generate(root, name)?);
        }
        Ok(catalog[&key].texts.clone())
    }
    fn generate(&self, root: &str, name: &str) -> Result<Candidates> {
        let bare = rv32::bare_name(name);
        if bare.is_empty()
            || bare.contains(['/', '\\', ':', '\0', '\n', '\r'])
            || bare.starts_with('-')
        {
            return Err(format!("unsupported symbol {name:?}"));
        }
        let rom = name.starts_with("rom:");
        if let Some(dir) = &self.args.ann_dir {
            let mut paths = Vec::new();
            // A firmware contract is not a fallback for a namesake in ROM.
            if !rom
                || !self.args.rom_roots
                || !self
                    .nodes
                    .iter()
                    .any(|n| n.name == bare || n.aliases.iter().any(|a| a == bare))
            {
                paths.push(dir.join(format!("{bare}.ann")));
            }
            if rom {
                paths.insert(0, dir.join(format!("{bare}.rom.ann")));
            }
            if let Some((_, suffix)) = self.args.variant.iter().find(|(n, _)| n == root) {
                // For "all-fd.tail8", try the most specific family first,
                // then the common tail8 contract of the ROM dependency.
                let mut variants = Vec::new();
                let mut family = suffix.as_str();
                loop {
                    if rom {
                        variants.push(dir.join(format!("{bare}.{family}.rom.ann")));
                    }
                    variants.push(dir.join(format!("{bare}.{family}.ann")));
                    let Some((_, tail)) = family.split_once('.') else {
                        break;
                    };
                    family = tail;
                }
                variants.extend(paths);
                paths = variants;
            }
            for path in paths {
                match fs::read_to_string(&path) {
                    Ok(s) => {
                        return Ok(Candidates {
                            texts: vec![s],
                            supplied: Some(path),
                            field: None,
                        });
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(format!("{}: {e}", path.display())),
                }
            }
        }
        if !self.args.infer {
            return Err(format!("missing annotation for {name}"));
        }
        let (texts, field) = if rom {
            rv32::batch_infer::rom_proposals(self.rom.ok_or("missing ROM")?, bare)?
        } else {
            rv32::batch_infer::proposals(self.elf, bare)?
        };
        Ok(Candidates {
            texts,
            supplied: None,
            field,
        })
    }

    fn extend(
        &self,
        root: &str,
        name: &str,
        choices: &mut BTreeMap<String, Vec<String>>,
        selected: &mut Contracts,
        baseline: Option<&Contracts>,
    ) -> Result<()> {
        for n in graph::closure(&self.nodes, name)? {
            if selected.contains_key(&n) {
                continue;
            }
            let mut variants = self.candidates(root, &n)?;
            if let Some(prior) = baseline
                && let Some(repair) = self.repairs.get(&n)
            {
                if let Some(text) = prior.get(&n) {
                    variants.push(text.clone());
                }
                if !variants.iter().any(|s| repaired(&n, s, repair).is_ok()) {
                    return Err(format!(
                        "{n}: repair must preserve the signature and targets"
                    ));
                }
                variants = vec![repair.clone()];
            }
            variants.reverse();
            selected.insert(
                n.clone(),
                variants
                    .pop()
                    .ok_or_else(|| format!("no candidate for {n}"))?,
            );
            choices.insert(n, variants);
        }
        Ok(())
    }

    fn target(&self, addr: u32) -> Result<&str> {
        let addr = self
            .rom
            .and_then(|rom| nocompiler_rv::rv32_elf::stub(&rom.bytes, addr).ok())
            .map_or(addr, |s| s.target);
        let mut matches = self.nodes.iter().filter(|n| n.entry == addr);
        match (matches.next(), matches.next()) {
            (Some(n), None) => Ok(&n.name),
            _ => Err(format!("no unique entry at {addr:#x}")),
        }
    }

    // A variant may make even direct calls dead. Grow a supplied closure
    // only at rejected call sites, checking the entire set after each addition.
    fn live_variant(&self, root: &str) -> Option<Contracts> {
        let mut trial = Contracts::new();
        let mut next = root;
        for _ in 0..64 {
            if trial.contains_key(next) {
                return None;
            }
            let options = self.candidates(root, next).ok()?;
            self.catalog
                .lock()
                .unwrap()
                .get(&(self.family(root), next.to_owned()))?
                .supplied
                .as_ref()?;
            trial.insert(next.to_owned(), options.first()?.clone());
            let refs: Vec<_> = trial
                .iter()
                .map(|(n, t)| (n.as_str(), t.as_str()))
                .collect();
            let (bad, rejects) = match rv32::check_set_rom(self.elf, self.rom, &refs, &[]) {
                Err((n, rv32::Failure::Record { rejects, .. })) => (n, rejects),
                Err(_) => return None,
                Ok(set) => {
                    let Some(m) = set.members.into_iter().find(|m| !m.outcome.accepted()) else {
                        return Some(trial);
                    };
                    (m.record.name, m.outcome.rejects)
                }
            };
            let bytes = if bad.starts_with("rom:") {
                self.rom?.bytes.as_slice()
            } else {
                self.elf
            };
            let code = nocompiler_rv::rv32_elf::function(bytes, rv32::bare_name(&bad)).ok()?;
            next = rv32::call_sites(&code).into_iter().find_map(|(k, addr)| {
                let dep = self.target(addr).ok()?;
                (!trial.contains_key(dep) && rejects.iter().any(|r| r.offset == Some(2 * k as u32)))
                    .then_some(dep)
            })?;
        }
        None
    }

    fn check(&self, root: &str, selected: &mut Contracts, blocker: &mut Value) -> Result<()> {
        if self.repairs.is_empty() {
            return self.attempt(root, selected, blocker, None);
        }
        // Reproduce propagated headers from this exact closure, including
        // candidates reached before a later rejection. Never trust a report.
        let mut baseline = Contracts::new();
        let _ = self.attempt(root, &mut baseline, &mut Value::Null, None);
        self.attempt(root, selected, blocker, Some(&baseline))
    }

    fn attempt(
        &self,
        root: &str,
        selected: &mut Contracts,
        blocker: &mut Value,
        baseline: Option<&Contracts>,
    ) -> Result<()> {
        let mut choices = BTreeMap::new();
        self.extend(root, root, &mut choices, selected, baseline)?;
        for _ in 0..64 {
            *blocker = Value::Null;
            let mut requested = BTreeSet::new();
            for (name, text) in selected.iter() {
                for addr in rv32::batch_target::requested(self.elf, self.rom, name, text)? {
                    let dep = self.target(addr)?;
                    if !selected.contains_key(dep) {
                        requested.insert(dep);
                    }
                }
            }
            if !requested.is_empty() {
                for dep in requested {
                    self.extend(root, dep, &mut choices, selected, baseline)?;
                }
                continue;
            }
            let refs: Vec<_> = selected
                .iter()
                .map(|(n, s)| (n.as_str(), s.as_str()))
                .collect();
            let result = rv32::check_set_rom(self.elf, self.rom, &refs, &[]);
            let (bad, reason) = match result {
                Err((n, f)) => {
                    *blocker = match &f {
                        rv32::Failure::Record { rejects, .. } if !rejects.is_empty() => {
                            analysis::rejection(&n, &rejects[0])
                        }
                        rv32::Failure::Set(msg) => {
                            json!({"rule":if msg.contains("overlap"){"overlap"}else{"set"},"message":msg})
                        }
                        _ => json!({"member":n,"rule":"input"}),
                    };
                    (n, format!("{f:?}"))
                }
                Ok(set) => {
                    let Some(m) = set.members.iter().rev().find(|m| !m.outcome.accepted()) else {
                        // Adding a proved assertion helper can propagate its stop through
                        // a dead call. Prefer the same contract without the dependency
                        // only if checking the original bytes proves that it is unused.
                        if selected.len() > 1
                            && set
                                .members
                                .iter()
                                .any(|m| m.record.name == root && !m.record.stops.is_empty())
                            && let Some(text) = selected.get(root)
                            && rv32::check_set_rom(self.elf, self.rom, &[(root, text)], &[])
                                .is_ok_and(|single| {
                                    single
                                        .members
                                        .iter()
                                        .all(|m| m.outcome.accepted() && m.record.stops.is_empty())
                                })
                        {
                            selected.retain(|name, _| name == root);
                        }
                        return Ok(());
                    };
                    *blocker = analysis::rejection(&m.record.name, &m.outcome.rejects[0]);
                    (m.record.name.clone(), format!("{:?}", m.outcome.rejects[0]))
                }
            };
            if self.args.infer
                && let Some((caller, text, addr)) =
                    rv32::batch_target::suggest(self.elf, self.rom, &refs)
            {
                self.extend(root, self.target(addr)?, &mut choices, selected, baseline)?;
                if selected.get(&caller) != Some(&text) {
                    selected.insert(caller, text);
                    continue;
                }
            }
            // Never rewrite supplied contracts or turn an inferred MMIO-sensitive
            // field into an unflagged contract through header modification.
            if self.args.infer
                && blocker["rule"] == "call"
                && (baseline.is_none() || !self.repairs.contains_key(&bad))
                && self
                    .catalog
                    .lock()
                    .unwrap()
                    .get(&(self.family(root), bad.clone()))
                    .is_some_and(|c| c.supplied.is_none() && c.field.is_none())
                && let Some(text) = backward::suggest(self, &bad, selected)
                && selected.get(&bad) != Some(&text)
            {
                selected.insert(bad, text);
                continue;
            }
            if let Some(next) = choices.get_mut(&bad).and_then(Vec::pop) {
                selected.insert(bad, next);
            } else {
                return Err(format!("{bad}: {reason}"));
            }
        }
        *blocker = json!({"rule":"candidate_limit"});
        Err("candidate limit reached".into())
    }
}

pub fn run(args: Args) -> ExitCode {
    match execute(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("safe batch: {e}");
            ExitCode::from(3)
        }
    }
}

fn execute(args: &Args) -> Result<bool> {
    if let Some(p) = &args.html
        && (p.exists() || args.report.as_ref() == Some(p))
    {
        return Err("HTML output must be a new, separate file".into());
    }
    if let Some(path) = &args.report
        && path.try_exists().map_err(|e| e.to_string())?
    {
        return Err(format!("report already exists: {}", path.display()));
    }
    if let Some(dir) = &args.ann_dir
        && !dir.is_dir()
    {
        return Err(format!("not an annotation directory: {}", dir.display()));
    }
    let elf = read(&args.elf)?;
    let rom = args.rom.as_deref().map(Rom::read).transpose()?;
    let mut nodes = graph::discover(&elf, rom.as_ref().map(|r| r.bytes.as_slice()), true)?;
    // Prefer the annotated alias only when it denotes exactly the same bytes.
    if let Some(dir) = &args.ann_dir {
        for n in &mut nodes {
            if n.issue.is_some() || n.aliases.is_empty() || n.name.starts_with("rom:") {
                continue;
            }
            let annotated = |name: &str| {
                !name.contains(['/', '\\', ':']) && dir.join(format!("{name}.ann")).is_file()
            };
            if annotated(&n.name) {
                continue;
            }
            if let Ok(code) = nocompiler_rv::rv32_elf::function(&elf, &n.name)
                && let Some(alias) = n.aliases.iter_mut().find(|a| {
                    annotated(a)
                        && nocompiler_rv::rv32_elf::function(&elf, a).is_ok_and(|other| {
                            other.base == code.base && other.halves == code.halves
                        })
                })
            {
                std::mem::swap(&mut n.name, alias);
            }
        }
    }
    let repairs = match &args.repairs {
        None => Contracts::new(),
        Some(p) => serde_json::from_slice(&read(p)?).map_err(|e| e.to_string())?,
    };
    let input = Input {
        catalog: Catalog::default(),
        args,
        elf: &elf,
        rom: rom.as_ref(),
        nodes,
        repairs,
    };
    // A second discovery graph can propose omitting cyclic dependencies.
    // It has no role in checking the original instructions or emitting Lean.
    let cycles = analysis::cycles(&input.nodes);
    let cyclic: BTreeSet<_> = cycles.iter().flatten().collect();
    let mut pruned = input.nodes.clone();
    for n in &mut pruned {
        n.deps.retain(|dep| !cyclic.contains(dep));
    }
    let fallback = Input {
        nodes: pruned,
        catalog: Catalog::default(),
        args,
        elf: &elf,
        rom: rom.as_ref(),
        repairs: input.repairs.clone(),
    };
    // Preserve incoming edges to a cycle member whose own contract makes
    // its recursive calls dead. This is a discovery hint only. Each caller
    // still needs a fresh check of every member using the original bytes.
    let reduced = std::cell::LazyCell::new(|| {
        let mut nodes = input.nodes.clone();
        let mut cuts = BTreeSet::new();
        for group in cycles.iter().filter(|g| g.len() > 1) {
            for n in nodes.iter_mut().filter(|n| group.contains(&n.name)) {
                if fallback
                    .check(&n.name, &mut Contracts::new(), &mut Value::Null)
                    .is_ok()
                {
                    n.deps.retain(|d| !group.contains(d));
                    cuts.insert(n.name.clone());
                }
            }
        }
        (
            cuts,
            Input {
                nodes,
                catalog: Catalog::default(),
                args,
                elf: &elf,
                rom: rom.as_ref(),
                repairs: input.repairs.clone(),
            },
        )
    });
    let mut roots = BTreeSet::new();
    for name in &args.function {
        let ids: Vec<_> = input
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| &n.name == name || n.aliases.contains(name))
            .map(|(i, _)| i)
            .collect();
        if ids.len() != 1 {
            return Err(format!("unknown or ambiguous root {name}"));
        }
        roots.insert(ids[0]);
    }
    let mut families = BTreeSet::new();
    for (root, suffix) in &args.variant {
        let supplied = |name: &str| {
            let n = rv32::bare_name(name);
            let dir = args.ann_dir.as_ref().unwrap();
            !n.contains(['/', '\\', ':'])
                && (dir.join(format!("{n}.{suffix}.ann")).is_file()
                    || (name.starts_with("rom:")
                        && dir.join(format!("{n}.{suffix}.rom.ann")).is_file()))
        };
        // A root contract can make a syntactic cycle unreachable. Validate
        // the selector here, then let the normal closure checks decide.
        let mut matches = input
            .nodes
            .iter()
            .filter(|n| &n.name == root || n.aliases.contains(root));
        if !matches.next().is_some_and(|n| &n.name == root)
            || matches.next().is_some()
            || !families.insert(root)
            || (!supplied(root)
                && !graph::closure(&input.nodes, root)?
                    .iter()
                    .any(|n| supplied(n)))
        {
            return Err(format!("duplicate or missing variant for {root}"));
        }
    }
    let mut rows = vec![];
    let mut used_repairs = BTreeSet::new();
    let mut jobs = vec![];
    let previous = args
        .previous
        .as_ref()
        .map(|path| -> Result<Value> {
            serde_json::from_slice(&read(path)?).map_err(|e| e.to_string())
        })
        .transpose()?;
    let cli_hash = hash(&read(&std::env::current_exe().map_err(|e| e.to_string())?)?);
    let identity = json!({"firmware_sha256":hash(&elf),"rom_sha256":input.rom.map(|_|rv32::rom::SHA256),"cli_sha256":cli_hash});
    let mut prior = report::Previous::default();
    if let Some(doc) = previous {
        if doc["schema"] != 1 {
            return Err("unsupported previous report".into());
        }
        let same = identity
            .as_object()
            .unwrap()
            .iter()
            .all(|(k, v)| doc[k] == *v);
        prior = report::Previous::load(
            &input.nodes,
            doc["rows"].as_array().ok_or("missing previous rows")?,
            same,
        )?;
    }
    for (id, node) in input.nodes.iter().enumerate() {
        let skip = if args.function.is_empty() {
            node.name.starts_with("rom:") != args.rom_roots
        } else {
            !roots.contains(&id)
        };
        if skip {
            continue;
        }
        let mut selected = Contracts::new();
        let mut blocker = Value::Null;
        let mut result = input.check(&node.name, &mut selected, &mut blocker);
        let mut cut_input = None;
        let mut residual = None;
        if result
            .as_ref()
            .is_err_and(|e| e.starts_with("call cycle: "))
            && !node.deps.is_empty()
        {
            // A supplied stack-neutral tail component can be checked as a
            // multi-entry loop. Do not infer partial contracts to break cycles.
            if let Some(group) = cycles
                .iter()
                .find(|g| g.len() > 1 && g.contains(&node.name))
                && let Some(component) = group
                    .iter()
                    .map(|n| {
                        if input.repairs.contains_key(n) {
                            return None;
                        }
                        let text = input.candidates(&node.name, n).ok()?.into_iter().next()?;
                        input
                            .catalog
                            .lock()
                            .unwrap()
                            .get(&(input.family(&node.name), n.clone()))?
                            .supplied
                            .as_ref()?;
                        Some((n.clone(), text))
                    })
                    .collect::<Option<Contracts>>()
                && rv32::check_set_rom(
                    input.elf,
                    input.rom,
                    &component
                        .iter()
                        .map(|(n, t)| (n.as_str(), t.as_str()))
                        .collect::<Vec<_>>(),
                    &[],
                )
                .is_ok_and(|set| set.members.iter().all(|m| m.outcome.accepted()))
            {
                selected = component;
                result = Ok(());
            }
            let mut trial = Contracts::new();
            if result.is_err()
                && fallback
                    .check(&node.name, &mut trial, &mut Value::Null)
                    .is_ok()
            {
                selected = trial;
                result = Ok(());
                cut_input = Some(&fallback);
            }
            if let Err(e) = &result
                && let Some(path) = e.strip_prefix("call cycle: ")
                && path.split(" -> ").any(|n| reduced.0.contains(n))
            {
                let mut trial = Contracts::new();
                let mut why = Value::Null;
                match reduced.1.check(&node.name, &mut trial, &mut why) {
                    Ok(()) => {
                        selected = trial;
                        result = Ok(());
                        cut_input = Some(&reduced.1);
                    }
                    Err(reason) => residual = Some(json!({"reason":reason,"blocker":why})),
                }
            }
        }
        // A syntactic dependency may be dead under the root contract. Drop it
        // only if the ordinary checker independently accepts the singleton.
        if result.is_err()
            && node.issue.is_none()
            && !node.deps.is_empty()
            && !input.repairs.contains_key(&node.name)
            && let Ok(candidates) = input.candidates(&node.name, &node.name)
            && let Some(text) = candidates.into_iter().find(|s| {
                rv32::check_set_rom(input.elf, input.rom, &[(&node.name, s)], &[])
                    .is_ok_and(|set| set.members.iter().all(|m| m.outcome.accepted()))
            })
        {
            selected = Contracts::from([(node.name.clone(), text)]);
            result = Ok(());
        }
        // A variant can make only some callees dead. Try the root and
        // explicitly annotated direct calls before reporting a missing
        // transitive dependency. Recheck their original code as a closed set.
        if result.is_err()
            && !input.family(&node.name).is_empty()
            && node.issue.is_none()
            && input.repairs.is_empty()
        {
            let mut trial = Contracts::new();
            for name in std::iter::once(&node.name).chain(&node.deps) {
                if let Ok(options) = input.candidates(&node.name, name)
                    && let Some(text) = options.first()
                    && input
                        .catalog
                        .lock()
                        .unwrap()
                        .get(&(input.family(&node.name), name.clone()))
                        .is_some_and(|source| source.supplied.is_some())
                {
                    trial.insert(name.clone(), text.clone());
                }
            }
            if trial.contains_key(&node.name)
                && trial.len() > 1
                && rv32::check_set_rom(
                    input.elf,
                    input.rom,
                    &trial
                        .iter()
                        .map(|(n, t)| (n.as_str(), t.as_str()))
                        .collect::<Vec<_>>(),
                    &[],
                )
                .is_ok_and(|set| set.members.iter().all(|m| m.outcome.accepted()))
            {
                selected = trial;
                result = Ok(());
            } else if let Some(live) = input.live_variant(&node.name) {
                selected = live;
                result = Ok(());
            }
        }
        let mut row = json!({"function":node.name,"entry":format!("{:#010x}",node.entry),"aliases":node.aliases,
            "direct":node.deps,"omitted_cyclic_dependencies":cut_input.is_some(),"annotations":selected,"result":"checked"});
        let family = input.family(&node.name);
        let mut review = vec![];
        let mut sources = BTreeMap::new();
        for (n, text) in &selected {
            let catalog = cut_input.unwrap_or(&input).catalog.lock().unwrap();
            let Some(source) = catalog.get(&(family.clone(), n.clone())) else {
                return Err(format!("no annotation source for {n}"));
            };
            let repair = input.repairs.contains_key(n);
            if repair {
                used_repairs.insert(n.clone());
            }
            let propagated = !source.texts.iter().any(|s| repaired(n, s, text).is_ok());
            let targets =
                |s: &str| rv32::ann::parse(s, rv32::bare_name(n)).map_or(0, |a| a.targets.len());
            sources.insert(n,json!({"origin":if source.supplied.is_some(){"supplied"}else{"inferred"},
                "path":source.supplied,"repair":repair,"propagated":propagated,"target_added":targets(text)>source.texts.first().map_or(0,|s|targets(s))}));
            if source
                .field
                .as_ref()
                .is_some_and(|field| repaired(n, field, text).is_ok())
            {
                review.push(n);
            }
        }
        row["sources"] = json!(sources);
        if let Err(e) = result {
            if let Some(why) = residual {
                row["after_cycle_cut"] = why;
            }
            row["result"] = json!("blocked");
            row["blocker"] = if blocker.is_null() {
                if let Some(path) = e.strip_prefix("call cycle: ") {
                    json!({"rule":"cycle","path":path.split(" -> ").collect::<Vec<_>>()})
                } else {
                    let member = e
                        .split_once(": ")
                        .map(|(n, _)| n)
                        .filter(|n| input.nodes.iter().any(|x| x.name == *n));
                    json!({"rule":"discovery","member":member})
                }
            } else {
                blocker
            };
            row["reason"] = Value::String(e);
        } else if !review.is_empty() {
            row["result"] = json!("needs_review");
            row["reason"] = json!(format!(
                "{}: inferred field borrow excludes MMIO; verify RAM provenance and supply an explicit contract",
                review.into_iter().cloned().collect::<Vec<_>>().join(", ")
            ));
        } else if args.changed_only
            && prior.exact(&row).is_some_and(|p| {
                p["same_inputs"] == true
                    && p["entry"] == row["entry"]
                    && p["annotations"] == row["annotations"]
                    && matches!(
                        p.get("prior_proof").unwrap_or(&p["result"]).as_str(),
                        Some("proved" | "proved_may_stop" | "proved_may_loop")
                    )
            })
        {
            row["result"] = json!("skipped_unchanged");
            let p = prior.exact(&row).unwrap();
            row["prior_proof"] = p.get("prior_proof").unwrap_or(&p["result"]).clone();
        } else if args.prove {
            jobs.push(proofs::Job {
                index: rows.len(),
                contracts: selected,
            });
        }
        rows.push(row);
    }
    if rows.is_empty() {
        return Err("no matching entries".into());
    }
    for n in input.repairs.keys().filter(|n| !used_repairs.contains(*n)) {
        eprintln!("safe batch: unused repair for {n}");
    }
    if args.prove && !jobs.is_empty() {
        proofs::run(&input, jobs, &mut rows)?;
    }
    report::write(&input, rows, prior, identity)
}
