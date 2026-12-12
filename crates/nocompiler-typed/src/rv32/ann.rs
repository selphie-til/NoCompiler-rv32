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
//! A separate `#: target SYMBOL` or `#: target 0xADDRESS` line names the callee of an indirect
//! call at an `[at LABEL]` block.
//!
//! (unit U15a) A header line `global SYM ro|rw` names a data object of the image: [`expand_globals`]
//! replaces it with `borrow ADDR ↦ bytes[SIZE] ro|rw`, the address and size of the symbol, before the
//! signature is read. A borrow with numbers for its base and length is a constant range, whose bytes
//! other agents may write at any moment (`Cap.constRange`, docs/isa/trust.md).
//!
//! (unit U15c) The header may write the linker symbol `__global_pointer$` ([`GP_SYM`]) for gp's value,
//! `in gp: int(__global_pointer$)`: [`expand_gp`] replaces it with the symbol's address.

use std::collections::BTreeMap;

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
    /// Explicit indirect callees, by byte offset, separate from invariants and joins.
    pub targets: BTreeMap<u32, AnnText>,
    /// The data objects the header's `global` lines named, `(symbol, address, size)`, in the order
    /// written ([`expand_globals`]); the report of the globals a function touches names them.
    pub globals: Vec<(String, u32, u32)>,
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
        if let Some(a) = t.strip_prefix("#:") {
            let a = a.trim();
            if a.is_empty() {
                continue;
            }
            if first_word(a) == "target" {
                let mut words = a.split_whitespace();
                let (Some("target"), Some(name), None) = (words.next(), words.next(), words.next())
                else {
                    return Err(AnnError {
                        line,
                        msg: "expected `target SYMBOL` or `target 0xADDRESS`".into(),
                    });
                };
                let offset = ann
                    .blocks
                    .last()
                    .filter(|_| !in_header)
                    .ok_or_else(|| AnnError {
                        line,
                        msg: "`target` must be inside an `[at LABEL]` block".into(),
                    })?
                    .offset;
                if let Some(prev) = ann.targets.insert(
                    offset,
                    AnnText {
                        text: name.to_string(),
                        line,
                    },
                ) {
                    return Err(AnnError {
                        line,
                        msg: format!(
                            "a second `target` at offset {offset:#x} (first on line {})",
                            prev.line
                        ),
                    });
                }
                continue;
            }
            let list = if in_header {
                &mut ann.header
            } else {
                &mut ann.blocks.last_mut().expect("a block was opened").annots
            };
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
    ann.blocks
        .retain(|b| !b.annots.is_empty() || !ann.targets.contains_key(&b.offset));
    Ok(ann)
}

/// A data object as [`expand_globals`] needs it: address, size, and whether `rw` may name it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalObj {
    pub addr: u32,
    pub size: u32,
    /// Why a store may not write it, when it is `ro` only: a firmware section without `SHF_WRITE`,
    /// or (unit U17b, `rom::Rom::global`) the ROM's data that becomes heap, or the mask ROM.
    pub ro_only: Option<String>,
}

/// Replace each clause `global SYM ro|rw` of the header with `borrow ADDR ↦ bytes[SIZE] ro|rw`,
/// looking the symbol up with `lookup`. Refused: a `global` outside the header, a clause without a
/// symbol and a mode, a symbol `lookup` refuses, `rw` on an object whose section is not writable,
/// and the same symbol twice.
pub fn expand_globals(
    ann: &mut Ann,
    lookup: impl Fn(&str) -> Result<GlobalObj, String>,
) -> Result<(), AnnError> {
    for b in &ann.blocks {
        for a in &b.annots {
            if a.text.split_whitespace().any(|w| w == "global") {
                return Err(AnnError {
                    line: a.line,
                    msg: "`global` belongs in the header (the signature)".into(),
                });
            }
        }
    }
    for h in &mut ann.header {
        if !h.text.split_whitespace().any(|w| w == "global") {
            continue;
        }
        let err = |msg: String| AnnError { line: h.line, msg };
        let words: Vec<&str> = h.text.split_whitespace().collect();
        let mut out: Vec<String> = Vec::new();
        let mut seen: Vec<&str> = Vec::new();
        let mut i = 0;
        while i < words.len() {
            if words[i] != "global" {
                out.push(words[i].to_string());
                i += 1;
                continue;
            }
            let (Some(sym), Some(mode)) = (words.get(i + 1), words.get(i + 2)) else {
                return Err(err(
                    "`global` needs a symbol and a mode: `global SYM ro|rw`".into(),
                ));
            };
            if *mode != "ro" && *mode != "rw" {
                return Err(err(format!(
                    "`global {sym} {mode}`: the mode is `ro` or `rw`"
                )));
            }
            if seen.contains(sym) {
                return Err(err(format!("`global {sym}` is named twice")));
            }
            seen.push(sym);
            let o = lookup(sym).map_err(|m| err(format!("`global {sym}`: {m}")))?;
            if *mode == "rw"
                && let Some(why) = &o.ro_only
            {
                return Err(err(format!("`global {sym} rw`: {why}")));
            }
            out.push(format!("borrow {} ↦ bytes[{}] {mode}", o.addr, o.size));
            ann.globals.push((sym.to_string(), o.addr, o.size));
            i += 3;
        }
        h.text = out.join(" ");
    }
    Ok(())
}

/// (unit U15c) The linker symbol whose address ESP-IDF keeps in gp: a signature writes
/// `in gp: int(__global_pointer$)`.
pub const GP_SYM: &str = "__global_pointer$";

/// Replace [`GP_SYM`] in the header with its address, from `lookup`, written as a number. Refused:
/// the symbol outside the header (where no kept register can be annotated), and a symbol `lookup`
/// refuses.
pub fn expand_gp(ann: &mut Ann, lookup: impl Fn() -> Result<u32, String>) -> Result<(), AnnError> {
    for b in &ann.blocks {
        for a in &b.annots {
            if a.text.contains(GP_SYM) {
                return Err(AnnError {
                    line: a.line,
                    msg: format!("`{GP_SYM}` belongs in the header (the signature's `in gp`)"),
                });
            }
        }
    }
    for h in &mut ann.header {
        if h.text.contains(GP_SYM) {
            let v = lookup().map_err(|m| AnnError {
                line: h.line,
                msg: format!("`{GP_SYM}`: {m}"),
            })?;
            h.text = h.text.replace(GP_SYM, &v.to_string());
        }
    }
    Ok(())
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
    fn globals_expand_in_the_header() {
        let obj = |w: bool| GlobalObj {
            addr: 0x40809024,
            size: 4,
            ro_only: (!w).then(|| "x is in .flash.rodata, which is not writable".into()),
        };
        let t = "#: fn f []\n#:   global xTickCount ro\n#:   out a0: int\n#:   stack 0\n";
        let mut a = parse(t, "f").unwrap();
        expand_globals(&mut a, |s| {
            assert_eq!(s, "xTickCount");
            Ok(obj(true))
        })
        .unwrap();
        assert_eq!(
            a.header[0].text,
            "fn f [] borrow 1082167332 ↦ bytes[4] ro out a0: int stack 0"
        );
        assert_eq!(a.globals, [("xTickCount".to_string(), 0x40809024, 4)]);
        let rw = "#: fn f []\n#:   global x rw\n";
        let mut a = parse(rw, "f").unwrap();
        let e = expand_globals(&mut a, |_| Ok(obj(false))).unwrap_err();
        assert!(e.msg.contains("not writable"), "{}", e.msg);
        let mut a = parse(rw, "f").unwrap();
        let e = expand_globals(&mut a, |_| Err("no symbol named x".into())).unwrap_err();
        assert!(e.msg.contains("no symbol named x"), "{}", e.msg);
        let mut a = parse("#: fn f []\n#:   global x\n", "f").unwrap();
        assert!(expand_globals(&mut a, |_| Ok(obj(true))).is_err());
        let mut a = parse("#: fn f []\n#:   global x ro\n#:   global x ro\n", "f").unwrap();
        assert!(expand_globals(&mut a, |_| Ok(obj(true))).is_err());
        let mut a = parse("#: fn f []\n[at .Lf_4]\n#: inv [] global x ro\n", "f").unwrap();
        assert!(expand_globals(&mut a, |_| Ok(obj(true))).is_err());
    }

    #[test]
    fn the_global_pointer_expands_in_the_header() {
        let t = "#: fn f []\n#:   in gp: int(__global_pointer$)\n#:   out a0: int\n";
        let mut a = parse(t, "f").unwrap();
        expand_gp(&mut a, || Ok(0x40807B04)).unwrap();
        assert_eq!(
            a.header[0].text,
            "fn f [] in gp: int(1082161924) out a0: int"
        );
        let mut a = parse(t, "f").unwrap();
        let e = expand_gp(&mut a, || Err("no ELF".into())).unwrap_err();
        assert!(e.msg.contains("no ELF"), "{}", e.msg);
        let mut a = parse(
            "#: fn f []\n[at .Lf_4]\n#: join [] a0: int(__global_pointer$)\n",
            "f",
        )
        .unwrap();
        assert!(expand_gp(&mut a, || Ok(4)).is_err());
        let mut a = parse("#: fn f []\n#:   out a0: int\n", "f").unwrap();
        expand_gp(&mut a, || panic!("no lookup without the symbol")).unwrap();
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
