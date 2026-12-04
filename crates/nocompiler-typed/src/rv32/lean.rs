//! The Lean module for a recorded function: the `Fn` term of `lean/NoCompiler/RV32/Check.lean`,
//! the function's `Code`, and the theorems the Lean checker decides.
//!
//! This is the record `check.rs` decided, written as Lean source (`phase4-design.md`, "U5 が出力する
//! 記録の形"). Lean's own `Fn.check` is run on it by `decide +kernel`. For an accepted function
//! the module also states `Meets` and applies `Fn.check_sound`; for a rejected one it states
//! that `check` is `false` and, when the first failing conjunct is known, that the conjuncts
//! before it hold and that one does not (the shape of the Lean negative tests in
//! `TypedTests/RV32Sum.lean`). Nothing in the module is trusted: the kernel checks it.

use super::check::{First, Fn, Loop, Outcome, Ty};
use super::witness::Witness;
use crate::formula::Formula;
use crate::lin::Lin;
use crate::sig::{CapKind, SigCap};
use crate::syntax::Mode;
use nocompiler_rv::rv32_elf::Code;
use std::fmt::Write as _;

/// The theorem that the Lean checker accepts the record on the code, decided by the kernel.
pub const CHK_THEOREM: &str = "theorem chk : fn.check code = true := by decide +kernel";

/// The statement `safe prove` stands on (decision Q6 of docs/rv32/phase4-design.md): the function
/// whose bytes are `code` meets its signature `fn.sig`, for every meaning `T` of its tokens,
/// with the code region `[(entry, 2 * size)]`, by `Fn.check_sound` from `chk`.
pub const MEETS_THEOREM: &str = "theorem meets (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig :=\n  fn.check_sound code T chk";

/// The statement that `meets` is not vacuous: for every meaning `T` of tokens, some state is an
/// entry state of the function (in the code region `meets` uses) and satisfies the precondition
/// of `fn.sig`, so the `Meets` quantifier over entry states is over a non-empty set; and the
/// permission of that run is `Protected` on `code`: nothing the function may write is a byte of
/// its code (the premise of `VerifiedImg.hw`; with read-write borrows it is a real condition).
/// Proved by `Fn.pre_sat` (`lean/NoCompiler/RV32/Sound/Sat.lean`) from the witness `wit`, which
/// also keeps the read-write ranges apart from the other ranges (`Separated`).
pub const PRE_SAT_THEOREM: &str = "theorem pre_sat (T : NoCompiler.RV32.TokEnv) :\n    ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),\n      NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧\n        (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧\n        NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=\n  fn.pre_sat code T chk wit (by decide +kernel)";

/// What `proved` is: both, in one theorem, so that the axioms Lean reports for it cover both.
pub const PROVED_THEOREM: &str = "theorem proved (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig ∧\n      ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),\n        NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧\n          (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧\n          NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=\n  ⟨meets T, pre_sat T⟩";

/// The theorems of an accepted module with a witness, in the order the module states them.
const THEOREMS: [(&str, &str); 4] = [
    ("chk", CHK_THEOREM),
    ("meets", MEETS_THEOREM),
    ("pre_sat", PRE_SAT_THEOREM),
    ("proved", PROVED_THEOREM),
];

/// Words that must not occur in a module `safe prove` hands to the kernel (the audit of the
/// text; the audit of the result is `#print axioms`, which no word list can replace). `unsafe`,
/// `implemented_by`, `extern`, `opaque`, `macro`, `syntax`, `elab`, `run_cmd`, `initialize`
/// and `set_option` are here because they are ways to put something other than a kernel
/// term between the statement and its proof.
const BANNED: [&str; 17] = [
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "ofReduceBool",
    "trustCompiler",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "macro",
    "syntax",
    "elab",
    "run_cmd",
    "initialize",
    "set_option",
];

/// Whether `text` holds `word` as a whole word.
fn has_word(text: &str, word: &str) -> bool {
    let id = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    text.match_indices(word).any(|(i, _)| {
        text[..i].chars().next_back().is_none_or(|c| !id(c))
            && text[i + word.len()..].chars().next().is_none_or(|c| !id(c))
    })
}

/// Check the text of an accepted module before Lean sees it: nothing banned, and the four
/// theorems are there exactly as `module` writes them (`chk`: the kernel decides the checker;
/// `meets`: `Meets` on the code the module defines, by `Fn.check_sound`; `pre_sat`: some entry
/// state satisfies the precondition, by `Fn.pre_sat` from a witness the kernel checks; `proved`:
/// both). A module without `pre_sat` is not `proved`.
pub fn audit(text: &str) -> Result<(), String> {
    if let Some(w) = BANNED.iter().find(|w| has_word(text, w)) {
        return Err(format!("the generated module contains `{w}`"));
    }
    for (what, theorem) in THEOREMS {
        if text.matches(theorem).count() != 1 {
            return Err(format!("the generated module lacks its `{what}` theorem"));
        }
    }
    if text.matches("theorem ").count() != THEOREMS.len() {
        return Err(
            "the generated module states other theorems than chk, meets, pre_sat and proved".into(),
        );
    }
    Ok(())
}

/// `IExpr`: `e c [(coef, var), ...]`, with `e` a helper the module defines.
fn iexpr(l: &Lin) -> String {
    let terms: Vec<String> = l
        .terms
        .iter()
        .map(|(v, c)| format!("({c}, {})", v.0))
        .collect();
    format!("(e ({}) [{}])", l.konst, terms.join(", "))
}

/// `Constr`.
fn constr(f: &Formula) -> String {
    match f {
        Formula::True => ".tt".into(),
        Formula::False => ".ff".into(),
        Formula::Ge(e) => format!(".le (e 0 []) {}", iexpr(e)),
        Formula::Eq(e) => format!(".eq {} (e 0 [])", iexpr(e)),
        Formula::Dvd(c, e) => format!(".dvd {c} {}", iexpr(e)),
        Formula::And(fs) => fold(fs, ".tt", ".and"),
        Formula::Or(fs) => fold(fs, ".ff", ".or"),
        Formula::Not(g) => format!(".not ({})", constr(g)),
    }
}

/// A right-nested binary connective, `unit` for none.
fn fold(fs: &[Formula], unit: &str, op: &str) -> String {
    match fs {
        [] => unit.to_string(),
        [x] => format!("({})", constr(x)),
        [x, rest @ ..] => format!("({op} ({}) {})", constr(x), fold(rest, unit, op)),
    }
}

fn conj(fs: &[Formula]) -> String {
    format!("({})", constr(&Formula::and(fs.to_vec())))
}

fn fields(fs: &std::collections::BTreeMap<i128, Lin>, byte: bool) -> Vec<String> {
    fs.iter()
        .map(|(off, e)| format!("{{ off := {off}, ty := {}, byte := {byte} }}", iexpr(e)))
        .collect()
}

fn cap(c: &SigCap) -> String {
    let kind = match &c.kind {
        CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields: fs,
            u8s,
        } => {
            let mut all = fields(fs, false);
            all.extend(fields(u8s, true));
            format!(
                ".bytes {{ base := {}, len := {}, mode := {}, heap := {heap}, fields := [{}] }}",
                iexpr(base),
                iexpr(len),
                if *mode == Mode::Ro { ".ro" } else { ".rw" },
                all.join(", ")
            )
        }
        CapKind::Token(t) => format!(".token {t:?}"),
    };
    format!(
        "{{ guard := {}, kind := {kind} }}",
        conj(std::slice::from_ref(&c.guard))
    )
}

fn borrow(c: &SigCap) -> String {
    let out = c
        .out_fields
        .as_ref()
        .map(|f| fields(f, false))
        .unwrap_or_default();
    format!("{{ cap := {}, outFields := [{}] }}", cap(c), out.join(", "))
}

fn regs(rs: &[(u8, Lin)]) -> String {
    let v: Vec<String> = rs
        .iter()
        .map(|(r, e)| format!("({r}, {})", iexpr(e)))
        .collect();
    format!("[{}]", v.join(", "))
}

fn ty(t: &Ty) -> String {
    let facts: Vec<String> = t.facts.iter().map(|f| format!("({})", constr(f))).collect();
    let slots: Vec<String> = t
        .slots
        .iter()
        .map(|(c, e)| format!("({c}, {})", iexpr(e)))
        .collect();
    format!(
        "{{ regs := {}, facts := [{}], slots := [{}] }}",
        regs(&t.regs),
        facts.join(", "),
        slots.join(", ")
    )
}

fn lp(l: &Loop) -> String {
    let vars: Vec<String> = l.vars.iter().map(|v| v.0.to_string()).collect();
    format!(
        "{{ head := {}, last := {}, vars := [{}], meas := {} }}",
        l.head,
        l.last,
        vars.join(", "),
        iexpr(&l.meas)
    )
}

/// `Sig`.
fn sig(f: &Fn) -> String {
    let s = &f.sig;
    let params: Vec<String> = s.params.iter().map(|v| v.0.to_string()).collect();
    let outv: Vec<String> = s.out_vars.iter().map(|v| v.0.to_string()).collect();
    let ins: Vec<(u8, Lin)> = s.ins.iter().map(|(r, e)| (r.0, e.clone())).collect();
    let outs: Vec<(u8, Lin)> = s.outs.iter().map(|(r, e)| (r.0, e.clone())).collect();
    let bs: Vec<String> = s.borrow.iter().map(borrow).collect();
    let take: Vec<String> = s.take.iter().map(cap).collect();
    let give: Vec<String> = s.give.iter().map(cap).collect();
    format!(
        "{{ params := [{}], inRegs := {}, borrow := [{}], take := [{}], pre := {}, outVars := [{}], outRegs := {}, give := [{}], post := {}, stack := {}, isPartial := {} }}",
        params.join(", "),
        regs(&ins),
        bs.join(", "),
        take.join(", "),
        conj(&s.pre),
        outv.join(", "),
        regs(&outs),
        give.join(", "),
        conj(&s.post),
        s.stack,
        s.partial
    )
}

/// A symbol name as it may appear inside a Lean block comment: nothing that could close the
/// comment or start new text (an ELF symbol may hold any byte).
fn comment_safe(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// The witness as a Lean `Wit`: the valuation, sp and ra.
fn wit(w: &Witness) -> String {
    let vals: Vec<String> = w.vals.iter().map(|(x, c)| format!("({x}, {c})")).collect();
    format!(
        "def wit : NoCompiler.RV32.Wit :=\n  {{ vals := [{}], sp := 0x{:08x}#32, ra := 0x{:08x}#32 }}",
        vals.join(", "),
        w.sp,
        w.ra
    )
}

/// The Lean module for the record `f` of the code `code`, whose verdict is `outcome`.
///
/// An accepted record with a witness (`witness::find`) gets all four theorems of [`audit`]. An
/// accepted one without a witness gets `chk` and `meets` only: that is not what `safe prove`
/// reports as proved. `module` names the Lean namespace it opens (it must not collide with the
/// library's).
pub fn module(
    f: &Fn,
    code: &Code,
    outcome: &Outcome,
    witness: Option<&Witness>,
    module: &str,
) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "import NoCompiler.RV32.Sound.Main\n\n/-\nGenerated by `nocompiler safe check|prove --target riscv32` (crates/nocompiler-typed/src/rv32/lean.rs).\nThe record of `{}`: the Lean checker decides it again, and `Fn.check_sound` turns an accepted\none into `Meets`. Nothing here is trusted: the kernel checks every line.\n-/\nnamespace {module}\n",
        comment_safe(&f.name)
    );
    let _ = writeln!(
        s,
        "private def e (c : Int) (ts : List (Int × Nat)) : NoCompiler.Typed.IExpr := ⟨c, ts⟩\n"
    );
    let _ = writeln!(s, "def code : NoCompiler.RV32.Code := {}\n", code.lean());
    let _ = writeln!(s, "def sig : NoCompiler.Typed.Sig := {}\n", sig(f));
    let reg_var: Vec<String> = f
        .reg_var
        .iter()
        .map(|(r, v)| format!("({r}, {})", v.0))
        .collect();
    let loops: Vec<String> = f.loops.iter().map(lp).collect();
    let _ = writeln!(s, "def types : List (Nat × NoCompiler.RV32.Ty) := [");
    for (i, (k, t)) in f.types.iter().enumerate() {
        let _ = writeln!(
            s,
            "  ({k}, {}){}",
            ty(t),
            if i + 1 < f.types.len() { "," } else { "" }
        );
    }
    let _ = writeln!(s, "]\n");
    let _ = writeln!(
        s,
        "def fn : NoCompiler.RV32.Fn :=\n  {{ sig := sig, entry := 0x{:08x}#32, size := {}, regVar := [{}],\n    loops := [{}], types := types, fresh := {} }}\n",
        f.entry,
        f.size,
        reg_var.join(", "),
        loops.join(", "),
        f.fresh
    );
    match outcome.first {
        None => {
            let _ = writeln!(
                s,
                "{CHK_THEOREM}\n\n/-- The function meets its signature, for every meaning of tokens. -/\n{MEETS_THEOREM}\n"
            );
            match witness {
                Some(w) => {
                    let _ = writeln!(
                        s,
                        "/-- The witness: a valuation of the parameters, an sp and an ra. -/\n{}\n\n/-- `meets` is not vacuous: some entry state satisfies the precondition. -/\n{PRE_SAT_THEOREM}\n\n/-- Both. -/\n{PROVED_THEOREM}\n\n#print axioms meets\n#print axioms pre_sat\n#print axioms proved",
                        wit(w)
                    );
                }
                None => {
                    let _ = writeln!(s, "#print axioms meets");
                }
            }
        }
        Some(first) => {
            let _ = writeln!(
                s,
                "theorem chk : fn.check code = false := by decide +kernel\n"
            );
            match first {
                First::StructOk => {
                    let _ = writeln!(s, "example : fn.structOk = false := by decide +kernel");
                }
                First::PointsOk => {
                    let _ = writeln!(s, "example : fn.structOk = true := by decide +kernel");
                    let _ = writeln!(s, "example : fn.pointsOk code = false := by decide +kernel");
                }
                First::EntryEdge => {
                    let _ = writeln!(s, "example : fn.structOk = true := by decide +kernel");
                    let _ = writeln!(s, "example : fn.pointsOk code = true := by decide +kernel");
                    let _ = writeln!(
                        s,
                        "example : fn.edge none fn.initTy 0 = false := by decide +kernel"
                    );
                }
                First::Instr(k) => {
                    let _ = writeln!(s, "example : fn.structOk = true := by decide +kernel");
                    let _ = writeln!(s, "example : fn.pointsOk code = true := by decide +kernel");
                    let _ = writeln!(
                        s,
                        "example : fn.edge none fn.initTy 0 = true := by decide +kernel"
                    );
                    let _ = writeln!(
                        s,
                        "example : (List.range {k}).all (fn.instr code) = true := by decide +kernel"
                    );
                    let _ = writeln!(
                        s,
                        "example : fn.instr code {k} = false := by decide +kernel"
                    );
                }
            }
        }
    }
    let _ = writeln!(s, "\nend {module}");
    s
}
