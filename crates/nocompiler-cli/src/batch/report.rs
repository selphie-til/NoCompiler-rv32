use super::*;
use std::fmt::Write as _;
use std::io::Write;

fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

fn html(doc: &Value) -> String {
    let mut page = String::from(
        "<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'><title>RV32 verification</title><style>body{font:16px/1.5 system-ui;color:#142e43;background:#f5f8fa;margin:4%}h1{letter-spacing:-.04em}table{background:white;border-collapse:collapse;width:100%}td,th{text-align:left;padding:10px;border-bottom:1px solid #dde5ec;vertical-align:top}th{background:#18354b;color:white}summary{cursor:pointer}pre{white-space:pre-wrap;overflow-wrap:anywhere}code{overflow-wrap:anywhere}b{display:inline-block;background:#dcece8;padding:8px;margin:4px}input{padding:10px;margin:12px 0}</style><h1>RV32 verification</h1>",
    );
    write!(
        page,
        "<p>Roots: {}</p>",
        escape(doc["roots"].as_str().unwrap())
    )
    .unwrap();
    for (status, count) in doc["counts"].as_object().unwrap() {
        write!(page, "<b>{} · {count}</b>", escape(status)).unwrap();
    }
    write!(
        page,
        "<p>Firmware SHA-256 <code>{}</code></p>",
        doc["firmware_sha256"].as_str().unwrap()
    )
    .unwrap();
    page.push_str("<p>Each verdict is conditional on the listed entry contract. Checked means Rust only. May loop does not guarantee return. May stop allows the named stops.</p><input type=search aria-label='Filter results' placeholder='Filter results' oninput=\"for(const r of document.querySelectorAll('tbody tr'))r.hidden=!r.textContent.toLowerCase().includes(this.value.toLowerCase())\"><table><thead><tr><th>Address<th>Function and evidence<th>Verdict</tr></thead><tbody>");
    for row in doc["rows"].as_array().unwrap() {
        write!(page,"<tr><td><code>{}</code></td><td><details><summary>{}</summary><pre>{}</pre></details></td><td>{}</td></tr>",
            escape(row["entry"].as_str().unwrap()),escape(row["function"].as_str().unwrap()),
            escape(&serde_json::to_string_pretty(row).unwrap()), escape(row["result"].as_str().unwrap())).unwrap();
    }
    page.push_str("</tbody></table></html>");
    page
}

// A unique function can move between builds. For repeated local names
// (e.g. delay_us), only an exact entry can identify the previous row.
#[derive(Default)]
pub(super) struct Previous {
    rows: BTreeMap<(String, String), Value>,
    ambiguous: BTreeSet<String>,
}

impl Previous {
    pub(super) fn load(nodes: &[Node], rows: &[Value], same: bool) -> Result<Self> {
        let mut prev = Self::default();
        let mut seen = BTreeSet::new();
        for n in nodes {
            if !seen.insert(&n.name) {
                prev.ambiguous.insert(n.name.clone());
            }
        }
        let mut old_names = BTreeSet::new();
        for row in rows {
            let name = row["function"]
                .as_str()
                .ok_or("missing previous function")?;
            let entry = row["entry"].as_str().ok_or("missing previous entry")?;
            if !old_names.insert(name) {
                prev.ambiguous.insert(name.to_owned());
            }
            let mut old = row.clone();
            old["same_inputs"] = json!(same);
            if prev
                .rows
                .insert((name.to_owned(), entry.to_owned()), old)
                .is_some()
            {
                return Err(format!("duplicate previous row for {name} at {entry}"));
            }
        }
        Ok(prev)
    }

    fn key(row: &Value) -> (String, String) {
        (
            row["function"].as_str().unwrap().to_owned(),
            row["entry"].as_str().unwrap().to_owned(),
        )
    }

    pub(super) fn exact(&self, row: &Value) -> Option<&Value> {
        self.rows.get(&Self::key(row))
    }

    fn take(&mut self, row: &Value) -> Option<Value> {
        let key = Self::key(row);
        if self.ambiguous.contains(&key.0) {
            return self.rows.remove(&key);
        }
        let old = self.rows.range((key.0.clone(), String::new())..).next()?.0;
        if old.0 != key.0 {
            return None;
        }
        self.rows.remove(&old.clone())
    }
}

pub(super) fn write(
    input: &Input<'_>,
    mut rows: Vec<Value>,
    mut old: Previous,
    mut doc: Value,
) -> Result<bool> {
    let mut counts = BTreeMap::new();
    let mut ok = true;
    for r in &mut rows {
        let status = r["result"].as_str().unwrap().to_owned();
        ok &= if input.args.prove {
            matches!(
                status.as_str(),
                "proved" | "proved_may_stop" | "proved_may_loop" | "skipped_unchanged"
            )
        } else {
            status == "checked"
        };
        *counts.entry(status).or_insert(0usize) += 1;
        if input.args.previous.is_some() {
            r["change"] = match old.take(r) {
                None => json!("added"),
                Some(p) => {
                    json!({"previous_result":p["result"],"result_changed":p["result"]!=r["result"],
                   "annotations_changed":p["annotations"]!=r["annotations"],"entry_changed":p["entry"]!=r["entry"]})
                }
            };
        }
    }
    doc["static_cycles"] = json!(analysis::cycles(&input.nodes));
    doc["blockers"] = analysis::summary(&rows);
    doc["roots"] = json!(if input.args.rom_roots {
        "rom"
    } else if input.args.function.is_empty() {
        "firmware"
    } else {
        "selected"
    });
    doc["schema"] = json!(1);
    doc["mode"] = json!(if input.args.prove { "prove" } else { "check" });
    doc["counts"] = json!(counts);
    doc["not_selected_from_previous"] =
        json!(old.rows.keys().map(|(name, _)| name).collect::<Vec<_>>());
    doc["rows"] = Value::Array(rows);
    if let Some(p) = &input.args.report {
        let mut f = fs::File::create_new(p).map_err(|e| format!("{}: {e}", p.display()))?;
        if p.extension().is_some_and(|ext| ext == "html") {
            f.write_all(html(&doc).as_bytes())
                .map_err(|e| e.to_string())?;
        } else {
            serde_json::to_writer_pretty(&mut f, &doc).map_err(|e| e.to_string())?;
        }
        println!("{}", doc["counts"]);
    } else {
        println!("{doc}");
    }
    if let Some(path) = &input.args.html {
        fs::File::create_new(path)
            .and_then(|mut f| f.write_all(html(&doc).as_bytes()))
            .map_err(|e| e.to_string())?;
    }
    Ok(ok)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn previous_rows_disambiguate_local_symbols_and_track_unique_moves() {
        let a = json!({"function":"delay_us","entry":"0x40807148","result":"blocked"});
        let b = json!({"function":"delay_us","entry":"0x40807286","result":"proved"});
        let c = json!({"function":"unique","entry":"0x1000"});
        let mut old = Previous::load(&[], &[a.clone(), b.clone(), c], true).unwrap();
        assert_eq!(old.exact(&b).unwrap()["result"], "proved");
        assert_eq!(old.take(&b).unwrap()["result"], "proved");
        assert!(
            old.take(&json!({"function":"delay_us","entry":"0x40000000"}))
                .is_none()
        );
        assert_eq!(old.take(&a).unwrap()["result"], "blocked");
        let moved = json!({"function":"unique","entry":"0x2000"});
        assert!(old.exact(&moved).is_none());
        assert_eq!(old.take(&moved).unwrap()["entry"], "0x1000");
        assert!(Previous::load(&[], &[a.clone(), a], true).is_err());
    }
}
