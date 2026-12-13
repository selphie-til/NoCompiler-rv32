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

pub(super) fn write(
    input: &Input<'_>,
    mut rows: Vec<Value>,
    mut old: BTreeMap<String, Value>,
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
            r["change"] = match old.remove(r["function"].as_str().unwrap()) {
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
    doc["schema"] = json!(1);
    doc["mode"] = json!(if input.args.prove { "prove" } else { "check" });
    doc["counts"] = json!(counts);
    doc["not_selected_from_previous"] = json!(old.keys().collect::<Vec<_>>());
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
