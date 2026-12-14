//! Pack compatible closed sets. A failed union is retried without cutting any root's dependencies.
use super::*;
use std::{
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

pub(super) struct Job {
    pub index: usize,
    pub contracts: Contracts,
}
fn union(group: &[Job]) -> Contracts {
    group.iter().flat_map(|j| j.contracts.clone()).collect()
}
fn pack(mut jobs: Vec<Job>, limit: usize) -> Vec<Vec<Job>> {
    jobs.sort_by_key(|j| std::cmp::Reverse(j.contracts.len()));
    let mut bins: Vec<(Contracts, Vec<Job>)> = vec![];
    for job in jobs {
        let best = bins
            .iter_mut()
            .filter_map(|(set, group)| {
                let mut added = 0;
                for (n, s) in &job.contracts {
                    match set.get(n) {
                        Some(other) if s != other => return None,
                        None => added += 1,
                        _ => {}
                    }
                }
                (added == 0 || set.len() + added <= limit).then_some((added, set, group))
            })
            .min_by_key(|x| x.0);
        if let Some((_, set, group)) = best {
            set.extend(job.contracts.clone());
            group.push(job);
        } else {
            bins.push((job.contracts.clone(), vec![job]));
        }
    }
    // Start the most annotation-heavy groups first to reduce the last
    // worker's tail. Identical contracts in a union are only charged once.
    bins.sort_by_cached_key(|(set, _)| {
        std::cmp::Reverse(set.values().map(String::len).sum::<usize>())
    });
    bins.into_iter().map(|(_, v)| v).collect()
}

fn audit(
    bytes: &[u8],
    expected: &BTreeSet<String>,
    uses_rom: bool,
) -> Result<BTreeMap<String, Value>> {
    let mut ledger = BTreeMap::new();
    for line in bytes.split(|&b| b == b'\n').filter(|l| !l.is_empty()) {
        let row: Value = serde_json::from_slice(line).map_err(|e| e.to_string())?;
        let name = row["function"]
            .as_str()
            .ok_or("missing function")?
            .to_owned();
        let members: Vec<String> =
            serde_json::from_value(row["set"].clone()).map_err(|e| e.to_string())?;
        if !expected.contains(&name)
            || ledger.contains_key(&name)
            || members.len() != expected.len()
            || members.into_iter().collect::<BTreeSet<_>>() != *expected
            || row["target"] != "riscv32"
            || row["theorem"].as_str().is_none_or(str::is_empty)
            || !matches!(
                row["result"].as_str(),
                Some("proved" | "proved_may_stop" | "proved_may_loop")
            )
            || row["axioms"] != json!(["propext", "Classical.choice", "Quot.sound"])
            || row.get("assumes").is_some()
            || ((uses_rom || row.get("rom").is_some())
                && (row["rom"]["sha256"] != rv32::rom::SHA256
                    || row["rom"]["name"] != rv32::rom::FILE))
        {
            return Err(format!("unexpected proof ledger for {name}"));
        }
        ledger.insert(name, row);
    }
    if expected.len() != ledger.len() {
        return Err("incomplete proof ledger".into());
    }
    Ok(ledger)
}

struct Runner<'a> {
    input: &'a Input<'a>,
    exe: PathBuf,
    elf: PathBuf,
    rom: Option<PathBuf>,
}
impl Runner<'_> {
    fn prove(&self, set: &Contracts) -> Result<BTreeMap<String, Value>> {
        let args = self.input.args;
        let refs: Vec<_> = set.iter().map(|(n, s)| (n.as_str(), s.as_str())).collect();
        let checked = rv32::check_set_rom(self.input.elf, self.input.rom, &refs, &[])
            .map_err(|e| format!("{e:?}"))?;
        if !checked.members.iter().all(|m| m.outcome.accepted()) {
            return Err("incompatible proof set".into());
        }
        for m in &checked.members {
            if set.contains_key(&m.record.name)
                && !self
                    .input
                    .nodes
                    .iter()
                    .any(|n| n.name == m.record.name && n.entry == m.code.base)
            {
                return Err(format!("unexpected entry for {}", m.record.name));
            }
        }
        let expected = set.keys().cloned().chain(checked.stubs).collect();
        let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
        let out = temp.path().join("proof.jsonl");
        let mut cmd = Command::new(&self.exe);
        cmd.args(["safe", "prove"])
            .arg(&self.elf)
            .arg("--out")
            .arg(&out)
            .args(["--mem", &args.mem, "--timeout", &args.timeout.to_string()]);
        if let Some(r) = &self.rom {
            cmd.arg("--rom").arg(r);
        }
        for (i, (name, s)) in set.iter().enumerate() {
            let p = temp.path().join(format!("{i}.ann"));
            fs::write(&p, s).map_err(|e| e.to_string())?;
            cmd.arg("--function").arg(name).arg("--ann").arg(p);
        }
        let result = cmd.output().map_err(|e| e.to_string())?;
        if !result.status.success() {
            let msg = format!(
                "{} {} {}",
                result.status,
                String::from_utf8_lossy(&result.stderr),
                String::from_utf8_lossy(&result.stdout)
            );
            return Err(msg.chars().take(2048).collect());
        }
        audit(&read(&out)?, &expected, checked.rom.is_some())
    }

    fn process(&self, group: &[Job], rows: &[Value], results: &mut Vec<(usize, Value)>) {
        let contracts = union(group);
        match self.prove(&contracts) {
            Err(_) if group.len() > 1 => {
                let (left, right) = group.split_at(group.len() / 2);
                self.process(left, rows, results);
                self.process(right, rows, results);
            }
            Err(reason) => results.push((
                group[0].index,
                json!({"result":"not_proved","reason":reason}),
            )),
            Ok(ledger) => {
                for j in group {
                    let n = rows[j.index]["function"].as_str().unwrap();
                    let proof = &ledger[n];
                    results.push((j.index,json!({"result":proof["result"],"proof":proof,"proof_annotations":contracts})));
                }
            }
        }
    }
}

pub(super) fn run(input: &Input<'_>, jobs: Vec<Job>, rows: &mut [Value]) -> Result<()> {
    // Keep a rechecked singleton separate: packing its syntactic callee back
    // into the set would also restore the unreachable stop in its theorem.
    let (isolated, rest): (Vec<_>, Vec<_>) = jobs.into_iter().partition(|j| {
        j.contracts.len() == 1
            && rows[j.index]["direct"]
                .as_array()
                .is_some_and(|a| !a.is_empty())
    });
    let mut bins = pack(rest, input.args.batch_size as usize);
    bins.extend(isolated.into_iter().map(|j| vec![j]));
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    // The child reads the exact bytes used for discovery, even if the original path changes.
    let elf = tmp.path().join("firmware.elf");
    fs::write(&elf, input.elf).map_err(|e| e.to_string())?;
    let rom = input
        .rom
        .map(|r| {
            let p = tmp.path().join(rv32::rom::FILE);
            fs::write(&p, &r.bytes)
                .map(|_| p)
                .map_err(|e| e.to_string())
        })
        .transpose()?;
    let runner = Runner {
        input,
        exe: std::env::current_exe().map_err(|e| e.to_string())?,
        elf,
        rom,
    };
    let next = AtomicUsize::new(0);
    let changes = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..bins.len().min(input.args.jobs as usize))
            .map(|_| {
                scope.spawn(|| {
                    let mut out = vec![];
                    while let Some(group) = bins.get(next.fetch_add(1, Ordering::Relaxed)) {
                        runner.process(group, rows, &mut out);
                    }
                    out
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().expect("proof worker failed"))
            .collect::<Vec<_>>()
    });
    for (i, v) in changes {
        rows[i]
            .as_object_mut()
            .unwrap()
            .extend(v.as_object().unwrap().clone());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sharing_never_replaces_a_contract() {
        let job = |names: &[(&str, &str)]| Job {
            index: 0,
            contracts: names
                .iter()
                .map(|(n, s)| (n.to_string(), s.to_string()))
                .collect(),
        };
        let bins = pack(
            vec![
                job(&[("a", "1"), ("b", "2")]),
                job(&[("b", "2")]),
                job(&[("b", "3")]),
            ],
            1,
        );
        assert_eq!(bins.len(), 2);
        assert_eq!(bins[0].len(), 2);
    }
    #[test]
    fn no_partial_or_stale_ledger() {
        let expected = BTreeSet::from(["x".into()]);
        let row=json!({"function":"x","set":["x"],"theorem":"ok","target":"riscv32","result":"proved","axioms":["propext","Classical.choice","Quot.sound"]}).to_string();
        assert!(audit(row.as_bytes(), &expected, false).is_ok());
        assert!(audit(row.as_bytes(), &expected, true).is_err());
        for invalid in [
            String::new(),
            format!("{row}\n{row}"),
            row.replace("proved", "checked"),
            row.replace("propext", "sorry"),
        ] {
            assert!(audit(invalid.as_bytes(), &expected, false).is_err());
        }
    }
}
