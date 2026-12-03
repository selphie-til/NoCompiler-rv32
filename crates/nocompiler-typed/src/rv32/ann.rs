//! The `.ann` file of one RV32 function: the format of `safe annotate` (docs/typed/cli.md), read
//! directly instead of being inserted into a skeleton (a function cut from firmware has no
//! assembly source).
//!
//! ```text
//! # lines before the first block are the header; `#` lines are comments
//! #: fn nc_sum [p, n]
//! #:   in     a0: int(p), a1: int(n)
//! #:   borrow p ↦ bytes[4n] ro
//! #:   where  4 ∣ p
//! #:   out    a0: int
//! #:   stack  0
//!
//! [at .Lnc_sum_4]
//! #: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i
//! ```
//!
//! `[header]` may start the header explicitly. `[at LABEL]` names an instruction by its byte
//! offset from the function's start: `.L<sym>_<hex offset>` (the labels `safe skeleton` writes
//! for RISC-V) or the symbol itself for offset 0. A `#:` line that starts with `fn`, `unsafe`,
//! `extern`, `partial`, `inv`, `join` or `with` begins an annotation; any other `#:` line
//! continues the one before it. Which annotations a point may carry, and what they mean, is
//! `infer.rs`.

/// A problem with the file, at a 1-based line.
#[derive(Debug, PartialEq, Eq)]
pub struct AnnError {
    pub line: usize,
    pub msg: String,
}

/// One annotation: its text (continuation lines joined) and the line it starts at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnText {
    pub text: String,
    pub line: usize,
}

/// The annotations after one `[at LABEL]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub label: String,
    /// The byte offset from the function's start the label names.
    pub offset: u32,
    pub line: usize,
    pub annots: Vec<AnnText>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ann {
    pub header: Vec<AnnText>,
    pub blocks: Vec<Block>,
}

const START_KW: &[&str] = &["fn", "unsafe", "extern", "partial", "inv", "join", "with"];

fn first_word(s: &str) -> &str {
    s.split(|c: char| c.is_whitespace() || "[(,:".contains(c))
        .next()
        .unwrap_or("")
}

/// `[header]` or `[at LABEL]`, as `safe annotate` reads them.
fn block_name(line: &str) -> Option<Option<&str>> {
    let inner = line.trim_end().strip_prefix('[')?.strip_suffix(']')?;
    if inner == "header" {
        return Some(None);
    }
    let label = inner.strip_prefix("at ")?;
    (!label.is_empty() && !label.contains(char::is_whitespace)).then_some(Some(label))
}

/// The byte offset a label of the function `sym` names: `sym` (0) or `.L<sym>_<hex>`.
pub fn label_offset(sym: &str, label: &str) -> Result<u32, String> {
    if label == sym {
        return Ok(0);
    }
    let hex = label
        .strip_prefix(".L")
        .and_then(|l| l.strip_prefix(sym))
        .and_then(|l| l.strip_prefix('_'))
        .ok_or_else(|| format!("label {label} is neither {sym} nor .L{sym}_<hex offset>"))?;
    if hex.is_empty() || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!(
            "label {label}: `{hex}` is not a hexadecimal offset"
        ));
    }
    u32::from_str_radix(hex, 16).map_err(|e| format!("label {label}: {e}"))
}

/// Read the `.ann` text of the function `sym`.
pub fn parse(text: &str, sym: &str) -> Result<Ann, AnnError> {
    let mut ann = Ann::default();
    // the annotation list being filled: the header, or the last block
    let mut in_header = true;
    for (n, raw) in text.lines().enumerate() {
        let line = n + 1;
        let t = raw.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(name) = block_name(t) {
            match name {
                None => {
                    if !ann.header.is_empty() || !ann.blocks.is_empty() {
                        return Err(AnnError {
                            line,
                            msg: "a second header block".into(),
                        });
                    }
                    in_header = true;
                }
                Some(label) => {
                    let offset = label_offset(sym, label).map_err(|msg| AnnError { line, msg })?;
                    if let Some(b) = ann.blocks.iter().find(|b| b.offset == offset) {
                        return Err(AnnError {
                            line,
                            msg: format!(
                                "a second block for offset {offset:#x} ({label}; line {} has it as {})",
                                b.line, b.label
                            ),
                        });
                    }
                    ann.blocks.push(Block {
                        label: label.to_string(),
                        offset,
                        line,
                        annots: vec![],
                    });
                    in_header = false;
                }
            }
            continue;
        }
        let list = if in_header {
            &mut ann.header
        } else {
            &mut ann.blocks.last_mut().expect("a block was opened").annots
        };
        if let Some(a) = t.strip_prefix("#:") {
            let a = a.trim();
            if a.is_empty() {
                continue;
            }
            match list.last_mut() {
                Some(prev) if !START_KW.contains(&first_word(a)) => {
                    prev.text.push(' ');
                    prev.text.push_str(a);
                }
                _ if !START_KW.contains(&first_word(a)) => {
                    return Err(AnnError {
                        line,
                        msg: format!(
                            "`{}` is not the start of an annotation (fn, inv, join, ...)",
                            first_word(a)
                        ),
                    });
                }
                _ => list.push(AnnText {
                    text: a.to_string(),
                    line,
                }),
            }
        } else if t.starts_with('#') {
            // a comment
        } else {
            return Err(AnnError {
                line,
                msg: "expected a `#:` annotation line, a `#` comment, `[header]` or `[at LABEL]`"
                    .into(),
            });
        }
    }
    Ok(ann)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn labels() {
        assert_eq!(label_offset("f", "f"), Ok(0));
        assert_eq!(label_offset("f", ".Lf_4"), Ok(4));
        assert_eq!(label_offset("nc_sum", ".Lnc_sum_1c"), Ok(0x1c));
        assert!(label_offset("f", ".Lg_4").is_err());
        assert!(label_offset("f", ".Lf_").is_err());
        assert!(label_offset("f", ".Lf_xyz").is_err());
        assert!(label_offset("f", ".Lf4").is_err());
    }

    #[test]
    fn blocks_and_continuations() {
        let t = "# about\n#: fn f [p]\n#:   in a0: int(p)\n#:   out a0: int\n\n[at .Lf_4]\n#: inv [i]\n#:   a5: int(i)\n#: with x := 1\n";
        let a = parse(t, "f").unwrap();
        assert_eq!(a.header.len(), 1);
        assert_eq!(a.header[0].line, 2);
        assert_eq!(a.header[0].text, "fn f [p] in a0: int(p) out a0: int");
        assert_eq!(a.blocks.len(), 1);
        assert_eq!(a.blocks[0].offset, 4);
        assert_eq!(a.blocks[0].annots.len(), 2);
        assert_eq!(a.blocks[0].annots[0].text, "inv [i] a5: int(i)");
    }

    #[test]
    fn errors() {
        assert_eq!(parse("[at .Lf_4]\n[at .Lf_4]\n", "f").unwrap_err().line, 2);
        assert!(parse("[at .Lf_4]\n[at .Lf_04]\n", "f").is_err());
        assert!(parse("#: in a0: int\n", "f").is_err());
        assert!(parse("nonsense\n", "f").is_err());
        assert!(parse("[at .Lg_4]\n", "f").is_err());
        assert!(parse("#: fn f []\n[header]\n", "f").is_err());
    }
}
