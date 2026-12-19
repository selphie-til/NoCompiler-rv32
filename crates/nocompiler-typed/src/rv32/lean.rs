//! The Lean module for a recorded function: the `Fn` term of `lean/NoCompiler/RV32/Check.lean`,
//! the function's `Code`, and the theorems the Lean checker decides.
//!
//! (Unit U20b) A function with stops (`Fn::stops`) gets `def stops` (`def stops_i` in a set) and
//! states `MeetsStop` with them instead of `Meets`; the audit pins the list. A function without
//! stops gets the module it got before, byte for byte.
//!
//! (Unit U23b) A `partial` function (`Sig::partial`; `isPartial := true` in its `Sig`) always gets
//! `def stops` (`[]` when it has none) and states `MeetsP` with them (`Fn.check_soundP`,
//! `Prog.soundP`): no termination. The audit pins `MeetsP` for it and `Meets` or `MeetsStop` for
//! every other function.
//!
//! This is the record `check.rs` decided, written as Lean source (`phase4-design.md`, "U5 が出力する
//! 記録の形"). Lean's own `Fn.check` is run on it by `decide +kernel`. For an accepted function
//! the module also states `Meets` and applies `Fn.check_sound`; for a rejected one it states
//! that `check` is `false` and, when the first failing conjunct is known, that the conjuncts
//! before it hold and that one does not (the shape of the Lean negative tests in
//! `TypedTests/RV32Sum.lean`). Nothing in the module is trusted: the kernel checks it.

use super::Assumed;
use super::check::{First, Fn, Loop, Outcome, Ty};
use super::witness::Witness;
use crate::formula::Formula;
use crate::lin::Lin;
use crate::sig::{CapKind, Sig, SigCap};
use crate::syntax::Mode;
use nocompiler_rv::rv32_elf::{Code, Image};
use std::fmt::Write as _;

/// The theorem that the Lean checker accepts the record on the code, decided by the kernel.
pub const CHK_THEOREM: &str = "theorem chk : fn.check code = true := by decide +kernel";

/// The statement `safe prove` stands on (decision Q6 of docs/rv32/phase4-design.md): the function
/// whose bytes are `code` meets its signature `fn.sig`, for every meaning `T` of its tokens,
/// with the code region `[(entry, 2 * size)]`, by `Fn.check_sound` from `chk`.
pub const MEETS_THEOREM: &str = "theorem meets (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig :=\n  fn.check_sound code T chk rfl";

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

/// (Unit U20b) `meets` for a function with stops: it meets its signature or reaches one of `stops`
/// (`def stops`, which the audit pins), by `Fn.check_sound_stop` from `chk`.
pub const MEETS_STOP_THEOREM: &str = "theorem meets (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.MeetsStop code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig stops :=\n  fn.check_sound_stop code T chk rfl";

/// (Unit U23b) `meets` for a `partial` function: it meets its signature without termination or
/// reaches one of `stops` (`def stops`, `[]` when it has none), by `Fn.check_soundP` from `chk`.
pub const MEETS_P_THEOREM: &str = "theorem meets (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.MeetsP code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig stops :=\n  fn.check_soundP code T chk rfl";

/// (Unit U23b) `proved` for a `partial` function.
pub const PROVED_P_THEOREM: &str = "theorem proved (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.MeetsP code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig stops ∧\n      ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),\n        NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧\n          (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧\n          NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=\n  ⟨meets T, pre_sat T⟩";

/// What a function's theorem states: `Meets`, (unit U20b) `MeetsStop` with its stops, or (unit
/// U23b) `MeetsP` with its stops, for a `partial` function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    Meets,
    Stop,
    Partial,
}

impl Claim {
    /// The claim of a function with `stops` whose signature is `partial` or not.
    pub fn of(stops: &[u32], partial: bool) -> Self {
        if partial {
            Claim::Partial
        } else if stops.is_empty() {
            Claim::Meets
        } else {
            Claim::Stop
        }
    }

    /// The claim of the record `f`.
    pub fn of_fn(f: &Fn) -> Self {
        Claim::of(&f.stop_addrs(), f.sig.partial)
    }

    /// The module defines the stops the theorem names.
    fn has_stops(self) -> bool {
        self != Claim::Meets
    }
}

/// (Unit U20b) `proved` for a function with stops.
pub const PROVED_STOP_THEOREM: &str = "theorem proved (T : NoCompiler.RV32.TokEnv) :\n    NoCompiler.RV32.MeetsStop code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig stops ∧\n      ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),\n        NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧\n          (NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧\n          NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=\n  ⟨meets T, pre_sat T⟩";

/// The theorems of an accepted module with a witness, in the order the module states them; with
/// stops, `meets` and `proved` state `MeetsStop` (unit U20b), and for a `partial` function `MeetsP`
/// (unit U23b).
fn theorems(claim: Claim) -> [(&'static str, &'static str); 4] {
    let (meets, proved) = match claim {
        Claim::Meets => (MEETS_THEOREM, PROVED_THEOREM),
        Claim::Stop => (MEETS_STOP_THEOREM, PROVED_STOP_THEOREM),
        Claim::Partial => (MEETS_P_THEOREM, PROVED_P_THEOREM),
    };
    [
        ("chk", CHK_THEOREM),
        ("meets", meets),
        ("pre_sat", PRE_SAT_THEOREM),
        ("proved", proved),
    ]
}

/// (Unit U20b) A list of stops as Lean's `List Word`: `[0x40804036#32, ...]`.
fn stops_list(stops: &[u32]) -> String {
    let v: Vec<String> = stops.iter().map(|a| format!("0x{a:08x}#32")).collect();
    format!("[{}]", v.join(", "))
}

/// (Unit U20b) `def stops` (`suffix` empty) or `def stops_i` (`suffix` `_i`): the stops the theorem
/// names. The output lists the same ones, and the audit pins this text.
pub fn stops_def(suffix: &str, stops: &[u32]) -> String {
    format!(
        "def stops{suffix} : List NoCompiler.RV32.Word := {}",
        stops_list(stops)
    )
}

/// (Unit U23b) The line `def NAME` (`head`, as `def sig :` or `def sig_i :`) ends with
/// `isPartial := PARTIAL }`: the claim the audit pins is the one the kernel checks.
fn audit_partial(text: &str, head: &str, partial: bool) -> Result<(), String> {
    let mut lines = text.lines().filter(|l| l.starts_with(head));
    match (lines.next(), lines.next()) {
        (Some(l), None) if l.ends_with(&format!("isPartial := {partial} }}")) => Ok(()),
        (Some(_), None) => Err(format!(
            "the generated module's `{}` does not say `isPartial := {partial}`",
            head.trim_end_matches(" :")
        )),
        _ => Err(format!(
            "the generated module lacks `{}`, or defines it more than once",
            head.trim_end_matches(" :")
        )),
    }
}

/// (Unit U20b) The `def stops` lines of a module: each of `defs` exactly once, and no other.
fn audit_stops(text: &str, defs: &[String]) -> Result<(), String> {
    for d in defs {
        if text.matches(d.as_str()).count() != 1 {
            return Err(format!(
                "the generated module lacks `{}`, as the checker wrote it",
                d.split(" :").next().unwrap_or(d)
            ));
        }
    }
    if text.matches("def stops").count() != defs.len() {
        return Err("the generated module defines stops other than the checker's".into());
    }
    Ok(())
}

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
/// both). A module without `pre_sat` is not `proved`. (Unit U20b) With `stops` (the record's, by
/// address), `meets` and `proved` state `MeetsStop` with `def stops`, which must be exactly that
/// list; without, no `def stops` is there. (Unit U23b) For a `partial` function (`partial`: the
/// record's signature is), `def stops` is there even when empty, the signature says
/// `isPartial := true`, and `meets` and `proved` state `MeetsP`; for any other function the
/// signature says `isPartial := false`.
pub fn audit(text: &str, stops: &[u32], partial: bool) -> Result<(), String> {
    if let Some(w) = BANNED.iter().find(|w| has_word(text, w)) {
        return Err(format!("the generated module contains `{w}`"));
    }
    let claim = Claim::of(stops, partial);
    let defs: Vec<String> = if claim.has_stops() {
        vec![stops_def("", stops)]
    } else {
        Vec::new()
    };
    audit_stops(text, &defs)?;
    audit_partial(text, "def sig :", partial)?;
    let theorems = theorems(claim);
    for (what, theorem) in theorems {
        if text.matches(theorem).count() != 1 {
            return Err(format!("the generated module lacks its `{what}` theorem"));
        }
    }
    if text.matches("theorem ").count() != theorems.len() {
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

/// A borrow, with its exit fields as the syntax means them: the entry fields when no `->` is
/// written (unit U18b; `borrowOk` accepts none or the entry ones).
fn borrow(c: &SigCap) -> String {
    let out = fields(&c.exit_fields(), false);
    format!("{{ cap := {}, outFields := [{}] }}", cap(c), out.join(", "))
}

fn regs(rs: &[(u8, Lin)]) -> String {
    let v: Vec<String> = rs
        .iter()
        .map(|(r, e)| format!("({r}, {})", iexpr(e)))
        .collect();
    format!("[{}]", v.join(", "))
}

// Formula stores normalized differences. Restore the syntactic shape that
// Form.tyx recognizes, but only for an exact match of the full disjunction.
fn point_fact(f: &Formula) -> String {
    if let Formula::Or(rows) = f
        && let [Formula::And(first), _, _, _] = rows.as_slice()
        && let [Formula::Eq(k), Formula::Ge(d), _] = first.as_slice()
        && super::check::srl_byte_fact(d, k).as_ref() == Some(f)
    {
        return format!("(NoCompiler.RV32.srlByteFact {} {})", iexpr(d), iexpr(k));
    }
    format!("({})", constr(f))
}

fn ty(t: &Ty) -> String {
    let facts: Vec<String> = t.facts.iter().map(point_fact).collect();
    let slots: Vec<String> = t
        .slots
        .iter()
        .map(|(c, e)| format!("({c}, {})", iexpr(e)))
        .collect();
    let dropped = if t.fields_dropped {
        ", fieldsDropped := true"
    } else {
        ""
    };
    let saved = t
        .saved_word
        .as_ref()
        .map(|(a, v)| format!(", savedWord := some ({}, {})", iexpr(a), iexpr(v)))
        .unwrap_or_default();
    format!(
        "{{ regs := {}, facts := [{}], slots := [{}]{dropped}{saved} }}",
        regs(&t.regs),
        facts.join(", "),
        slots.join(", ")
    )
}

/// The tails (unit U16), as Lean's `List (List Nat)`.
fn tails(f: &Fn) -> String {
    let ts: Vec<String> = f
        .tails
        .iter()
        .map(|t| {
            let ks: Vec<String> = t.iter().map(|k| k.to_string()).collect();
            format!("[{}]", ks.join(", "))
        })
        .collect();
    format!("[{}]", ts.join(", "))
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
    sig_term(&f.sig)
}

/// `Sig`, from the resolved signature.
fn sig_term(s: &Sig) -> String {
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

/// The witness as a Lean `Wit`: the valuation, sp, ra and (unit U18b) the words of memory the
/// fields read.
fn wit(w: &Witness) -> String {
    let vals: Vec<String> = w.vals.iter().map(|(x, c)| format!("({x}, {c})")).collect();
    let words: Vec<String> = w
        .words
        .iter()
        .map(|(a, v)| format!("(0x{a:08x}#32, 0x{v:08x}#32)"))
        .collect();
    format!(
        "def wit : NoCompiler.RV32.Wit :=\n  {{ vals := [{}], sp := 0x{:08x}#32, ra := 0x{:08x}#32, words := [{}] }}",
        vals.join(", "),
        w.sp,
        w.ra,
        words.join(", ")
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
    let claim = Claim::of_fn(f);
    let (sound, meets) = match claim {
        Claim::Meets => ("Fn.check_sound", "Meets"),
        Claim::Stop => ("Fn.check_sound_stop", "MeetsStop"),
        Claim::Partial => ("Fn.check_soundP", "MeetsP"),
    };
    let _ = writeln!(
        s,
        "import NoCompiler.RV32.Sound.Main\n\n/-\nGenerated by `nocompiler safe check|prove --target riscv32` (crates/nocompiler-typed/src/rv32/lean.rs).\nThe record of `{}`: the Lean checker decides it again, and `{sound}` turns an accepted\none into `{meets}`. Nothing here is trusted: the kernel checks every line.\n-/\nnamespace {module}\n",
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
    let stops = f.stop_addrs();
    let has_stops = claim.has_stops();
    if has_stops {
        let _ = writeln!(
            s,
            "/-- The stops the function calls or jumps to (functions that never return to their caller: {}). -/\n{}\n",
            if f.stops.is_empty() {
                "none".to_string()
            } else {
                f.stops
                    .iter()
                    .map(|(_, n)| comment_safe(n))
                    .collect::<Vec<_>>()
                    .join(", ")
            },
            stops_def("", &stops)
        );
    }
    let _ = writeln!(
        s,
        "def fn : NoCompiler.RV32.Fn :=\n  {{ sig := sig, entry := 0x{:08x}#32, size := {}, regVar := [{}],\n    loops := [{}], types := types, fresh := {}, tails := {}{} }}\n",
        f.entry,
        f.size,
        reg_var.join(", "),
        loops.join(", "),
        f.fresh,
        tails(f),
        if has_stops { ", stops := stops" } else { "" }
    );
    let [_, (_, meets), _, (_, proved)] = theorems(claim);
    let meets_doc = match claim {
        Claim::Meets => "/-- The function meets its signature, for every meaning of tokens. -/",
        Claim::Stop => {
            "/-- The function meets its signature or reaches one of its stops, for every meaning of tokens. -/"
        }
        Claim::Partial => {
            "/-- The function meets its signature without termination (every prefix of every run is safe, and a run that leaves returns as the signature says) or reaches one of its stops, for every meaning of tokens. -/"
        }
    };
    match outcome.first {
        None => {
            let _ = writeln!(s, "{CHK_THEOREM}\n\n{meets_doc}\n{meets}\n");
            match witness {
                Some(w) => {
                    let _ = writeln!(
                        s,
                        "/-- The witness: a valuation of the parameters, an sp and an ra. -/\n{}\n\n/-- `meets` is not vacuous: some entry state satisfies the precondition. -/\n{PRE_SAT_THEOREM}\n\n/-- Both. -/\n{proved}\n\n#print axioms meets\n#print axioms pre_sat\n#print axioms proved",
                        wit(w)
                    );
                }
                None => {
                    let _ = writeln!(s, "#print axioms meets");
                }
            }
        }
        Some(First::NoReturn) => {
            let _ = writeln!(
                s,
                "/-- The Lean checker accepts the record. Rust refuses the function (unit U20b): every path\n    the facts allow ends at a stop, and the signature does not say `ensures false`. -/\n{CHK_THEOREM}"
            );
        }
        Some(First::NoExit) => {
            let _ = writeln!(
                s,
                "/-- The Lean checker accepts the record. Rust refuses the function (unit U23b): it is\n    `partial`, some live point reaches no return, tail call or stop, and the signature does not say\n    `ensures false`. -/\n{CHK_THEOREM}"
            );
        }
        Some(first) => {
            let _ = writeln!(
                s,
                "theorem chk : fn.check code = false := by decide +kernel\n"
            );
            match first {
                First::NoReturn | First::NoExit => {}
                First::StructOk => {
                    let _ = writeln!(s, "example : fn.structOk = false := by decide +kernel");
                }
                First::FieldsOk => {
                    let _ = writeln!(s, "example : fn.structOk = true := by decide +kernel");
                    let _ = writeln!(s, "example : fn.fieldsOk = false := by decide +kernel");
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

// ---- a closed set of functions (U9b) ----

/// `Code.Disjoint`: the segments of the image are pairwise apart and none wraps around the
/// address space, decided by the kernel. Without it two segments could disagree about a byte, no
/// memory would hold the image, and `Meets` would hold vacuously.
pub const DISJOINT_THEOREM: &str = "theorem disjoint : code.Disjoint = true := by decide +kernel";

/// Some memory holds the whole image (`Code.Loaded`), from `disjoint`.
pub const LOADED_THEOREM: &str =
    "theorem loaded : ∃ m, code.Loaded m :=\n  NoCompiler.RV32.Code.exists_loaded code disjoint";

/// Every function of the list is accepted on the image, and every callee in a table is a later
/// function of the list with the same entry, signature and full region (`Prog.ok`), decided by the
/// kernel.
pub const SET_CHK_THEOREM: &str =
    "theorem chk : NoCompiler.RV32.Prog.ok code prog = true := by decide +kernel";

/// The same for a set with assumed callees (U9c): a callee in a table is a later function of the
/// list or one of the entries of `assumed` (`Prog.okA`).
pub const SET_CHK_ASSUMING_THEOREM: &str =
    "theorem chk : NoCompiler.RV32.Prog.okA code assumed prog = true := by decide +kernel";

/// The hypothesis of the theorems of a set with assumed callees: every assumed callee, run on
/// its own bytes in `code`, meets its signature on its own region. Nothing proves it; the
/// theorems `meets_i`, `proved_i` and `proved` hold if it does.
pub const ASSUME_HYP: &str = "(hA : ∀ p ∈ assumed, NoCompiler.RV32.Meets code p.2.2 p.1 T p.2.1)";

/// (Unit U20c) The same when an assumed callee may stop: every assumed callee, run on its own bytes
/// in `code`, meets its signature or reaches one of its stops (the ones its screen found, the last
/// item of its entry in `assumed`), on its own region.
pub const ASSUME_STOP_HYP: &str =
    "(hA : ∀ p ∈ assumed, NoCompiler.RV32.MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2)";

/// (Unit U23c) The same when an assumed callee is `partial`: every assumed callee, run on its own
/// bytes in `code`, meets its signature without termination or reaches one of its stops when it is
/// `partial` (`MeetsP`), and meets it or reaches one of its stops when it is not (`MeetsStop`).
pub const ASSUME_LOOP_HYP: &str = "(hA : ∀ p ∈ assumed, if p.2.1.isPartial then NoCompiler.RV32.MeetsP code p.2.2.1 p.1 T p.2.1 p.2.2.2 else NoCompiler.RV32.MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2)";

/// (Unit U20c) The `chk` of a set with an assumed callee that may stop (`Prog.okAS`): the caller's
/// stops hold the assumed callee's.
pub const SET_CHK_ASSUMING_STOP_THEOREM: &str =
    "theorem chk : NoCompiler.RV32.Prog.okAS code assumed prog = true := by decide +kernel";

/// How a set module assumes callees: none, each with `Meets` (unit U9c), or (unit U20c) each with
/// `MeetsStop` and its stops, when one of them may stop, or (unit U23c) `MeetsP` for a `partial`
/// one and `MeetsStop` for the others, with their stops, when one of them is `partial`. A set
/// whose assumed callees have no stops and none `partial` gets the module it got before U20c.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assuming {
    No,
    Meets,
    Stops,
    Loops,
}

impl Assuming {
    pub fn of(assumed: &[Assumed]) -> Self {
        if assumed.is_empty() {
            Assuming::No
        } else if assumed.iter().any(|a| a.sig.partial) {
            Assuming::Loops
        } else if assumed.iter().all(|a| a.stops.is_empty()) {
            Assuming::Meets
        } else {
            Assuming::Stops
        }
    }

    fn any(self) -> bool {
        self != Assuming::No
    }

    /// The hypothesis on the assumed callees.
    fn hyp(self) -> &'static str {
        match self {
            Assuming::Stops => ASSUME_STOP_HYP,
            Assuming::Loops => ASSUME_LOOP_HYP,
            _ => ASSUME_HYP,
        }
    }

    /// The `Prog` theorems' infix: `A` (`Prog.okA`, `Prog.soundA`) or `AS` (`Prog.okAS`,
    /// `Prog.soundAS`); (unit U23c) the set with a `partial` assumed callee is decided by
    /// `Prog.okAS` too ([`Assuming::sound_infix`] differs).
    fn infix(self) -> &'static str {
        match self {
            Assuming::No => "",
            Assuming::Meets => "A",
            Assuming::Stops | Assuming::Loops => "AS",
        }
    }

    /// The infix of the `Prog.sound` theorems: [`Assuming::infix`], but (unit U23c) `AL`
    /// (`Prog.soundAL`, `soundALStop`, `soundALP`) when an assumed callee is `partial`.
    fn sound_infix(self) -> &'static str {
        if self == Assuming::Loops {
            "AL"
        } else {
            self.infix()
        }
    }

    /// The `assumed` list holds each callee's stops (units U20c, U23c).
    fn with_stops(self) -> bool {
        matches!(self, Assuming::Stops | Assuming::Loops)
    }
}

/// `def asig_k` of the assumed callee `k`: the signature of its `.ann`.
pub fn asig_def(k: usize, a: &Assumed) -> String {
    format!(
        "def asig_{k} : NoCompiler.Typed.Sig := {}",
        sig_term(&a.sig)
    )
}

/// `def assumed`: the assumed callees, each as (entry, signature, own region), and (unit U20c),
/// when one of them may stop, its stops too. The output lists the same ones, and the audit pins
/// this text.
pub fn assumed_def(assumed: &[Assumed]) -> String {
    let stops = Assuming::of(assumed).with_stops();
    let items: Vec<String> = assumed
        .iter()
        .enumerate()
        .map(|(k, a)| {
            let st = if stops {
                let addrs: Vec<u32> = a.stops.iter().map(|(x, _)| *x).collect();
                format!(", {}", stops_list(&addrs))
            } else {
                String::new()
            };
            format!(
                "(0x{:08x}#32, asig_{k}, {}{st})",
                a.code.base,
                dom(&a.dom())
            )
        })
        .collect();
    format!(
        "def assumed : List (NoCompiler.RV32.Word × NoCompiler.Typed.Sig × NoCompiler.RV32.Dom{}) :=\n  [{}]",
        if stops {
            " × List NoCompiler.RV32.Word"
        } else {
            ""
        },
        items.join(", ")
    )
}

/// `Meets` of the function `i`, or (unit U20b) `MeetsStop` with `stops_i` when it has stops, or
/// (unit U23b) `MeetsP` with `stops_i` when it is `partial`.
fn meets_stmt(i: usize, claim: Claim) -> String {
    match claim {
        Claim::Meets => {
            format!("NoCompiler.RV32.Meets code fn_{i}.fullDom fn_{i}.entry T fn_{i}.sig")
        }
        Claim::Stop => format!(
            "NoCompiler.RV32.MeetsStop code fn_{i}.fullDom fn_{i}.entry T fn_{i}.sig stops_{i}"
        ),
        Claim::Partial => format!(
            "NoCompiler.RV32.MeetsP code fn_{i}.fullDom fn_{i}.entry T fn_{i}.sig stops_{i}"
        ),
    }
}

fn pre_sat_stmt(i: usize) -> String {
    format!(
        "∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),\n      NoCompiler.RV32.Entry fn_{i}.fullDom fn_{i}.entry s ∧\n        (NoCompiler.RV32.Sig.spec fn_{i}.sig T).pre a s ∧\n        NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn_{i}.sig T).perm a s)"
    )
}

fn proved_stmt(i: usize, claim: Claim) -> String {
    format!(
        "{} ∧\n      ({}) ∧\n      ∃ m, code.Loaded m",
        meets_stmt(i, claim),
        pre_sat_stmt(i)
    )
}

/// The function `i` meets its signature on its full region, from `chk` by `Prog.sound`; (unit
/// U20b) with stops, it meets its signature or reaches one of `stops_i`, by `Prog.soundStop`;
/// (unit U23b) `partial`, without termination, by `Prog.soundP`.
pub fn set_meets_theorem(i: usize, assuming: Assuming, claim: Claim) -> String {
    let suffix = match claim {
        Claim::Meets => "",
        Claim::Stop => "Stop",
        Claim::Partial => "P",
    };
    if assuming.any() {
        return format!(
            "theorem meets_{i} (T : NoCompiler.RV32.TokEnv)\n    {} :\n    {} :=\n  NoCompiler.RV32.Prog.sound{}{suffix} code T assumed hA prog chk fn_{i} (by simp [prog])",
            assuming.hyp(),
            meets_stmt(i, claim),
            assuming.sound_infix()
        );
    }
    format!(
        "theorem meets_{i} (T : NoCompiler.RV32.TokEnv) :\n    {} :=\n  NoCompiler.RV32.Prog.sound{suffix} code T prog chk fn_{i} (by simp [prog])",
        meets_stmt(i, claim)
    )
}

/// Some entry state of the function `i` satisfies its precondition, by `Fn.pre_sat_in` on the
/// witness `wit_i`, which the kernel checks.
pub fn set_pre_sat_theorem(i: usize, assuming: Assuming) -> String {
    let of_mem = if assuming.any() {
        format!(
            "NoCompiler.RV32.Prog.check{}_of_mem code assumed prog chk",
            assuming.infix()
        )
    } else {
        "NoCompiler.RV32.Prog.check_of_mem code prog chk".to_string()
    };
    format!(
        "theorem pre_sat_{i} (T : NoCompiler.RV32.TokEnv) :\n    {} :=\n  fn_{i}.pre_sat_in code T ({of_mem} fn_{i} (by simp [prog]))\n    fn_{i}.fullDom wit_{i} (by decide +kernel)",
        pre_sat_stmt(i)
    )
}

/// What `proved` is for the function `i`: the three together, so that the axioms Lean reports
/// cover all.
pub fn set_proved_theorem(i: usize, assuming: Assuming, claim: Claim) -> String {
    if assuming.any() {
        return format!(
            "theorem proved_{i} (T : NoCompiler.RV32.TokEnv)\n    {} :\n    {} :=\n  ⟨meets_{i} T hA, pre_sat_{i} T, loaded⟩",
            assuming.hyp(),
            proved_stmt(i, claim)
        );
    }
    format!(
        "theorem proved_{i} (T : NoCompiler.RV32.TokEnv) :\n    {} :=\n  ⟨meets_{i} T, pre_sat_{i} T, loaded⟩",
        proved_stmt(i, claim)
    )
}

/// The one theorem `safe prove` audits for a set: every function's `proved_i` (`claims[i]`: what
/// the function `i` states).
pub fn set_proved_all_theorem(claims: &[Claim], assuming: Assuming) -> String {
    let n = claims.len();
    let stmts: Vec<String> = (0..n)
        .map(|i| format!("({})", proved_stmt(i, claims[i])))
        .collect();
    let app = if assuming.any() { " hA" } else { "" };
    let mut proof = format!("proved_{} T{app}", n - 1);
    for i in (0..n - 1).rev() {
        proof = format!("⟨proved_{i} T{app}, {proof}⟩");
    }
    let hyp = if assuming.any() {
        format!("\n    {} :", assuming.hyp())
    } else {
        " :".to_string()
    };
    format!(
        "theorem proved (T : NoCompiler.RV32.TokEnv){hyp}\n    {} :=\n  {proof}",
        stmts.join(" ∧\n    ")
    )
}

/// The theorems of a set module, in the order the module states them (`claims[i]`: what the
/// function `i` states).
fn set_theorems(claims: &[Claim], assuming: Assuming) -> Vec<(String, String)> {
    let chk = set_chk(assuming);
    let mut v = vec![
        ("disjoint".to_string(), DISJOINT_THEOREM.to_string()),
        ("chk".to_string(), chk.to_string()),
        ("loaded".to_string(), LOADED_THEOREM.to_string()),
    ];
    for (i, c) in claims.iter().enumerate() {
        v.push((format!("meets_{i}"), set_meets_theorem(i, assuming, *c)));
        v.push((format!("pre_sat_{i}"), set_pre_sat_theorem(i, assuming)));
        v.push((format!("proved_{i}"), set_proved_theorem(i, assuming, *c)));
    }
    v.push((
        "proved".to_string(),
        set_proved_all_theorem(claims, assuming),
    ));
    v
}

/// The `chk` theorem of a set module.
fn set_chk(assuming: Assuming) -> &'static str {
    match assuming {
        Assuming::No => SET_CHK_THEOREM,
        Assuming::Meets => SET_CHK_ASSUMING_THEOREM,
        Assuming::Stops | Assuming::Loops => SET_CHK_ASSUMING_STOP_THEOREM,
    }
}

/// [`audit`] for the module of a closed set: nothing banned, and exactly the theorems
/// [`set_module`] writes (the same ones for each function, indexed), each once. `stops[i]` are the
/// stops of the function `i` (unit U20b): `def stops_i` must be exactly that list when it is not
/// empty, and `meets_i` and `proved_i` state `MeetsStop` with it. (Unit U23b) `partial[i]`: the
/// function `i` is `partial` (its record's signature is); then `def stops_i` is there even when
/// empty, `sig_i` says `isPartial := true`, and `meets_i` and `proved_i` state `MeetsP`.
pub fn audit_set(
    text: &str,
    stops: &[Vec<u32>],
    partial: &[bool],
    assumed: &[Assumed],
) -> Result<(), String> {
    if stops.is_empty() {
        return Err("a set module has at least one function".into());
    }
    if partial.len() != stops.len() {
        return Err("the audit needs whether each function is `partial`".into());
    }
    if let Some(w) = BANNED.iter().find(|w| has_word(text, w)) {
        return Err(format!("the generated module contains `{w}`"));
    }
    let claims: Vec<Claim> = stops
        .iter()
        .zip(partial)
        .map(|(st, p)| Claim::of(st, *p))
        .collect();
    let defs: Vec<String> = stops
        .iter()
        .zip(&claims)
        .enumerate()
        .filter(|(_, (_, c))| c.has_stops())
        .map(|(i, (st, _))| stops_def(&format!("_{i}"), st))
        .collect();
    audit_stops(text, &defs)?;
    for (i, p) in partial.iter().enumerate() {
        audit_partial(text, &format!("def sig_{i} :"), *p)?;
    }
    let theorems = set_theorems(&claims, Assuming::of(assumed));
    if !assumed.is_empty() {
        // the list of assumed callees and their signatures are what the hypothesis is about
        let defs = std::iter::once(("the `assumed` list".to_string(), assumed_def(assumed))).chain(
            assumed
                .iter()
                .enumerate()
                .map(|(k, a)| (format!("`asig_{k}`"), asig_def(k, a))),
        );
        for (what, def) in defs {
            if text.matches(def.as_str()).count() != 1 {
                return Err(format!(
                    "the generated module lacks {what}, as the checker wrote it"
                ));
            }
        }
        if text.matches("def assumed").count() != 1 {
            return Err("the generated module defines `assumed` more than once".into());
        }
    }
    for (what, theorem) in &theorems {
        if text.matches(theorem.as_str()).count() != 1 {
            return Err(format!("the generated module lacks its `{what}` theorem"));
        }
    }
    if text.matches("theorem ").count() != theorems.len() {
        return Err(
            "the generated module states other theorems than disjoint, chk, loaded and meets, pre_sat, proved for each function"
                .into(),
        );
    }
    Ok(())
}

/// A function of a set module, with the witness that its precondition can hold.
pub struct Member<'a> {
    pub f: &'a Fn,
    pub witness: &'a Witness,
}

/// `Dom`: `[(base, bytes), ...]`.
fn dom(d: &[(u32, u64)]) -> String {
    let v: Vec<String> = d
        .iter()
        .map(|(b, n)| format!("(0x{b:08x}#32, {n})"))
        .collect();
    format!("[{}]", v.join(", "))
}

/// The Lean module for a closed set of accepted functions (`members`, callers first, each with
/// its witness) on the image `image`: the records, `Prog.ok` decided by the kernel, the image's
/// segments disjoint, and for each function `meets_i`, `pre_sat_i` and `proved_i`; `proved` is
/// all of them (what `safe prove` audits). Names are `fn_i`, `sig_i`, `types_i` and `wit_i` for
/// the function at index `i`.
pub fn set_module(members: &[Member], assumed: &[Assumed], image: &Image, module: &str) -> String {
    let n = members.len();
    let mode = Assuming::of(assumed);
    let assuming = mode.any();
    let claims: Vec<Claim> = members.iter().map(|m| Claim::of_fn(m.f)).collect();
    let has: Vec<bool> = claims.iter().map(|c| c.has_stops()).collect();
    let mut s = String::new();
    let names: Vec<String> = members.iter().map(|m| comment_safe(&m.f.name)).collect();
    let ok = format!("Prog.ok{}", mode.infix());
    let sound = format!("Prog.sound{}", mode.sound_infix());
    let _ = writeln!(
        s,
        "import NoCompiler.RV32.Sound.Prog\nimport NoCompiler.RV32.Sound.Sat\nimport NoCompiler.RV32.Image\n\n/-\nGenerated by `nocompiler safe check|prove --target riscv32` (crates/nocompiler-typed/src/rv32/lean.rs).\n{}.\nThe records are decided again by the Lean checker (`{}`), the image's segments are disjoint,\nand `{}` turns the accepted set into `Meets` for each function{}.\nNothing here is trusted: the kernel checks every line.\n-/\nnamespace {module}\n",
        if assuming {
            format!(
                "A set of functions, with callees whose contract is assumed ({}) and not proved: {}",
                assumed
                    .iter()
                    .map(|a| comment_safe(&a.name))
                    .collect::<Vec<_>>()
                    .join(", "),
                names.join(", ")
            )
        } else {
            format!("A closed set of functions: {}", names.join(", "))
        },
        ok,
        sound,
        if mode == Assuming::Loops {
            ", if every assumed callee meets its signature (without termination if it is `partial`) or reaches one of its stops on its own bytes (a hypothesis of the theorems, which nothing here proves)"
        } else if mode == Assuming::Stops {
            ", if every assumed callee meets its signature or reaches one of its stops on its own bytes (a hypothesis of the theorems, which nothing here proves)"
        } else if assuming {
            ", if every assumed callee meets its signature on its own bytes (a hypothesis of the theorems, which nothing here proves)"
        } else {
            ", with no callee assumed"
        }
    );
    let _ = writeln!(
        s,
        "private def e (c : Int) (ts : List (Int × Nat)) : NoCompiler.Typed.IExpr := ⟨c, ts⟩\n"
    );
    let _ = writeln!(s, "def code : NoCompiler.RV32.Code := {}\n", image.lean());
    for (i, m) in members.iter().enumerate() {
        let _ = writeln!(s, "def sig_{i} : NoCompiler.Typed.Sig := {}\n", sig(m.f));
    }
    for (k, a) in assumed.iter().enumerate() {
        let _ = writeln!(
            s,
            "/-- Assumed, not proved: `{}`. -/\n{}\n",
            comment_safe(&a.name),
            asig_def(k, a)
        );
    }
    if !assumed.is_empty() {
        let _ = writeln!(
            s,
            "/-- The callees whose contract is assumed: the theorems below hold if each, run on its own bytes in `code`, meets its signature{}. Nothing here proves that. -/\n{}\n",
            match mode {
                Assuming::Stops =>
                    " or reaches one of its stops (the last item: the stops its screen found)",
                Assuming::Loops =>
                    " (without termination if it is `partial`) or reaches one of its stops (the last item: the stops its screen found)",
                _ => "",
            },
            assumed_def(assumed)
        );
    }
    for (i, m) in members.iter().enumerate() {
        let f = m.f;
        let reg_var: Vec<String> = f
            .reg_var
            .iter()
            .map(|(r, v)| format!("({r}, {})", v.0))
            .collect();
        let loops: Vec<String> = f.loops.iter().map(lp).collect();
        let _ = writeln!(s, "def types_{i} : List (Nat × NoCompiler.RV32.Ty) := [");
        for (j, (k, t)) in f.types.iter().enumerate() {
            let _ = writeln!(
                s,
                "  ({k}, {}){}",
                ty(t),
                if j + 1 < f.types.len() { "," } else { "" }
            );
        }
        let _ = writeln!(s, "]\n");
        let callees: Vec<String> = f
            .callees
            .iter()
            .map(|c| {
                // the callee's signature is the one `sig_j` of the member it is
                let sig_name = members
                    .iter()
                    .position(|m2| m2.f.entry == c.entry && m2.f.name == c.name)
                    .map(|j| format!("sig_{j}"))
                    .or_else(|| {
                        assumed
                            .iter()
                            .position(|a| a.code.base == c.entry && a.name == c.name)
                            .map(|k| format!("asig_{k}"))
                    })
                    .unwrap_or_else(|| sig_term(&c.sig));
                format!("(0x{:08x}#32, {sig_name}, {})", c.entry, dom(&c.dom))
            })
            .collect();
        if has[i] {
            let _ = writeln!(
                s,
                "/-- The stops `{}` calls or jumps to (functions that never return to their caller: {}). -/\n{}\n",
                names[i],
                if f.stops.is_empty() {
                    "none".to_string()
                } else {
                    f.stops
                        .iter()
                        .map(|(_, n)| comment_safe(n))
                        .collect::<Vec<_>>()
                        .join(", ")
                },
                stops_def(&format!("_{i}"), &f.stop_addrs())
            );
        }
        let _ = writeln!(
            s,
            "def fn_{i} : NoCompiler.RV32.Fn :=\n  {{ sig := sig_{i}, entry := 0x{:08x}#32, size := {}{}, regVar := [{}],\n    loops := [{}], types := types_{i}, fresh := {}, tails := {},\n    callees := [{}]{} }}\n",
            f.entry,
            f.size,
            if f.start == 0 {
                String::new()
            } else {
                format!(", start := {}", f.start)
            },
            reg_var.join(", "),
            loops.join(", "),
            f.fresh,
            tails(f),
            callees.join(", "),
            if has[i] {
                format!(", stops := stops_{i}")
            } else {
                String::new()
            }
        );
    }
    let list: Vec<String> = (0..n).map(|i| format!("fn_{i}")).collect();
    let _ = writeln!(
        s,
        "def prog : List NoCompiler.RV32.Fn := [{}]\n",
        list.join(", ")
    );
    let _ = writeln!(
        s,
        "/-- The segments are pairwise apart. -/\n{DISJOINT_THEOREM}\n\n/-- Every function is accepted, and every callee is a later function of the list{}. -/\n{}\n\n/-- Some memory holds the whole image. -/\n{LOADED_THEOREM}\n",
        if assuming {
            " or an assumed callee"
        } else {
            ""
        },
        set_chk(mode)
    );
    for (i, m) in members.iter().enumerate() {
        let _ = writeln!(
            s,
            "/-- `{}` meets its signature{} on its full region, for every meaning of tokens. -/\n{}\n\n/-- The witness: a valuation of the parameters, an sp and an ra. -/\n{}\n\n/-- `meets_{i}` is not vacuous: some entry state satisfies the precondition. -/\n{}\n\n/-- All three. -/\n{}\n",
            names[i],
            match claims[i] {
                Claim::Meets => "",
                Claim::Stop => " or reaches one of its stops",
                Claim::Partial =>
                    " without termination (every prefix of every run is safe) or reaches one of its stops",
            },
            set_meets_theorem(i, mode, claims[i]),
            wit_n(m.witness, i),
            set_pre_sat_theorem(i, mode),
            set_proved_theorem(i, mode, claims[i])
        );
    }
    let _ = writeln!(
        s,
        "/-- Every function of the set. -/\n{}\n",
        set_proved_all_theorem(&claims, mode)
    );
    let _ = writeln!(s, "#print axioms proved\nend {module}");
    s
}

/// `wit` for the function `i`.
fn wit_n(w: &Witness, i: usize) -> String {
    wit(w).replacen("def wit :", &format!("def wit_{i} :"), 1)
}
