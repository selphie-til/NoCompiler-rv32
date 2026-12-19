//! The RV32 checker (`nocompiler_typed::rv32`) on three functions cut from the ESP32-C61
//! firmware fixture (`tests/rv32/fixtures/esp32c61.elf`), each with its `.ann` file next to it,
//! and on `.ann` variants that must be rejected, each by the rule and at the parcel offset named
//! here. `tests/rv32_lean.rs` runs the Lean checker on the same records.
//!
//! No tool is needed: the ELF and the `.ann` files are in the repository.

use nocompiler_typed::rv32::check::{First, Rule};
use nocompiler_typed::rv32::{
    Checked, Failure, SetChecked, SetError, check_code, check_function, check_set,
};
use std::path::{Path, PathBuf};

#[path = "arith/mod.rs"]
mod arith;
#[path = "backtail/mod.rs"]
mod backtail;
#[path = "cmp/mod.rs"]
mod cmp;
#[path = "csr/mod.rs"]
mod csr;
#[path = "frames/mod.rs"]
mod frames;
#[path = "io/mod.rs"]
mod io;
#[path = "noreturn/mod.rs"]
mod noreturn;
#[path = "partial/mod.rs"]
mod partial;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn elf() -> Vec<u8> {
    std::fs::read(root().join("tests/rv32/fixtures/esp32c61.elf")).unwrap()
}

fn ann(name: &str) -> String {
    std::fs::read_to_string(root().join(format!("tests/rv32/fixtures/{name}.ann"))).unwrap()
}

/// `text` with the first `from` replaced by `to`; fails if `from` is not there, so a variant
/// cannot silently become the original.
fn mutate(text: &str, from: &str, to: &str) -> String {
    assert!(text.contains(from), "{from:?} is not in the .ann file");
    text.replacen(from, to, 1)
}

fn run(name: &str, ann_text: &str) -> Result<Checked, Failure> {
    check_function(&elf(), name, ann_text)
}

fn accepted(name: &str) -> Checked {
    let c = run(name, &ann(name)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
    c
}

/// The record is made and the checker refuses it: the first failing instruction and the
/// rejections as (rule, byte offset).
fn rejected(name: &str, ann_text: &str) -> (First, Vec<(Rule, Option<u32>)>, String) {
    let c = run(name, ann_text).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    assert!(!c.outcome.accepted(), "{name} was accepted");
    let rs = c
        .outcome
        .rejects
        .iter()
        .map(|r| (r.rule, r.offset))
        .collect();
    let msg = c.outcome.rejects[0].msg.clone();
    (c.outcome.first.unwrap(), rs, msg)
}

#[test]
fn constant_field_guards_must_match_the_loaded_slice() {
    for (name, suffix, from, to, rule, offset) in [
        (
            "vQueueDelete",
            "slice",
            "0x0001ffff",
            "0x0000ffff",
            Rule::Call,
            0x1a,
        ),
        (
            "mbedtls_mutex_lock",
            "slice",
            "int(0)",
            "int(1)",
            Rule::Load,
            6,
        ),
        (
            "spi_flash_chip_generic_get_caps",
            "slice",
            "int(0xc22018)",
            "int(0x204018)",
            Rule::Call,
            0x2e,
        ),
        (
            "regdma_link_get_instance",
            "mode",
            "p - 4",
            "p - 8",
            Rule::Ret,
            0x50,
        ),
    ] {
        let text = ann(&format!("{name}.{suffix}"));
        assert!(run(name, &text).unwrap().outcome.accepted(), "{name}");
        let rejects = match run(name, &mutate(&text, from, to)) {
            Ok(c) => c.outcome.rejects,
            Err(Failure::Record { rejects, .. }) => rejects,
            Err(e) => panic!("{name}: {e:?}"),
        };
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == rule && r.offset == Some(offset)),
            "{name}: {rejects:?}"
        );
    }
}

#[test]
fn the_three_functions_are_checked() {
    for name in ["nc_sum", "nc_qmul", "nc_pixel_index"] {
        let c = accepted(name);
        assert!(
            c.record.queries.get() > 0,
            "{name}: no entailment was asked"
        );
    }
    // the record has a type exactly at the instruction starts (parcels 0..13 of nc_sum, minus the
    // second parcel of the two 32-bit instructions)
    let sum = accepted("nc_sum");
    let points: Vec<usize> = sum.record.types.iter().map(|(k, _)| *k).collect();
    assert_eq!(points, vec![0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12]);
    assert_eq!(sum.record.loops.len(), 1);
    assert_eq!(
        (sum.record.loops[0].head, sum.record.loops[0].last),
        (2, 12)
    );
    let qmul = accepted("nc_qmul");
    assert_eq!(qmul.record.entry, 0x4200626e);
    assert_eq!(
        qmul.record
            .types
            .iter()
            .map(|(k, _)| *k)
            .collect::<Vec<_>>(),
        vec![0, 2, 4, 5, 6, 7]
    );
}

// ---- nc_sum ----

#[test]
fn nc_sum_buffer_four_bytes_short() {
    let a = mutate(&ann("nc_sum"), "bytes[4n]", "bytes[4n - 4]");
    let (first, rs, msg) = rejected("nc_sum", &a);
    // the lw at parcel 9 (offset 0x12): the last word is outside the range
    assert_eq!(first, First::Instr(9));
    assert_eq!(rs, vec![(Rule::Load, Some(0x12))]);
    assert!(msg.contains("not known to end inside"), "{msg}");
}

#[test]
fn nc_sum_alignment() {
    let none = mutate(&ann("nc_sum"), "#:   where  4 ∣ p\n", "");
    let (first, rs, msg) = rejected("nc_sum", &none);
    assert_eq!(
        (first, rs),
        (First::Instr(9), vec![(Rule::Load, Some(0x12))])
    );
    assert!(msg.contains("multiple of 4"), "{msg}");
    let half = mutate(&ann("nc_sum"), "4 ∣ p", "2 ∣ p");
    let (first, rs, _) = rejected("nc_sum", &half);
    assert_eq!(
        (first, rs),
        (First::Instr(9), vec![(Rule::Load, Some(0x12))])
    );
}

#[test]
fn nc_sum_measures() {
    // a measure that does not move, and one that grows: the backward edge (c.j at 0x18)
    for m in ["n", "i"] {
        let a = mutate(&ann("nc_sum"), "decreases n − i", &format!("decreases {m}"));
        let (first, rs, msg) = rejected("nc_sum", &a);
        assert_eq!(first, First::Instr(12), "{m}");
        assert_eq!(rs, vec![(Rule::Rank, Some(0x18))], "{m}");
        assert!(msg.contains("does not lower the measure"), "{m}: {msg}");
    }
}

#[test]
fn nc_sum_without_the_loop_annotation() {
    let a = mutate(
        &ann("nc_sum"),
        "[at .Lnc_sum_4]\n#: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i\n",
        "",
    );
    let (first, rs, msg) = rejected("nc_sum", &a);
    assert_eq!(first, First::Instr(12));
    assert_eq!(rs, vec![(Rule::Rank, Some(0x18))]);
    assert!(msg.contains("not the head of a loop"), "{msg}");
}

#[test]
fn nc_sum_without_the_loop_facts() {
    // nothing known of i: not even that the load is at or above the buffer
    let a = mutate(&ann("nc_sum"), "where 0 ≤ i ≤ n ", "");
    let (first, rs, msg) = rejected("nc_sum", &a);
    assert_eq!(first, First::Instr(9));
    assert_eq!(rs, vec![(Rule::Load, Some(0x12)), (Rule::Rank, Some(0x18))]);
    assert!(msg.contains("not known to be at or above"), "{msg}");
}

#[test]
fn nc_sum_register_with_the_wrong_type_at_the_head() {
    // a0 is the pointer on the way in, not the counter: the entry-side edge (parcel 1 -> 2)
    let a = mutate(
        &ann("nc_sum"),
        "a5: int(i), a4: int",
        "a5: int(i), a4: int, a0: int(i)",
    );
    let (first, rs, msg) = rejected("nc_sum", &a);
    assert_eq!(first, First::Instr(1));
    assert_eq!(rs[0], (Rule::Edge, Some(0x2)));
    assert!(msg.contains("edge to offset 0x4"), "{msg}");
}

#[test]
fn nc_sum_read_write_borrow_is_in_the_profile() {
    // loads read a read-write range as well as a read-only one
    let a = mutate(&ann("nc_sum"), "bytes[4n] ro", "bytes[4n] rw");
    let c = run("nc_sum", &a).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
}

#[test]
fn borrows_outside_the_profile() {
    // a heap capability, a byte field, exit fields other than the entry ones: the validity of the
    // capability would read the allocator, or a field would not hold at every point (unit U18b
    // accepts word fields, the same on entry and exit)
    for (what, from, to) in [
        ("heap", "bytes[4n] ro", "bytes[4n] rw heap"),
        ("byte field", "bytes[4n] ro", "bytes[4n] ro {0: u8(0)}"),
        (
            "other exit fields",
            "bytes[4n] ro",
            "bytes[4n] ro {0: int(0)} -> {0: int(1)}",
        ),
    ] {
        let a = mutate(&ann("nc_sum"), from, to);
        let (first, rs, msg) = rejected("nc_sum", &a);
        assert_eq!(
            (first, rs),
            (First::StructOk, vec![(Rule::Sig, None)]),
            "{what}"
        );
        assert!(msg.contains("outside the profile"), "{what}: {msg}");
    }
}

// ---- vListInitialiseItem, vListInitialise: stores to a read-write range ----

#[test]
fn the_store_functions_are_checked() {
    let item = accepted("vListInitialiseItem");
    assert_eq!(item.record.entry, 0x4200b28c);
    let list = accepted("vListInitialise");
    assert_eq!(list.record.entry, 0x4200b278);
    // one type at each instruction start: 0, 2, 3, 4, 5, 6, 7, 9
    let points: Vec<usize> = list.record.types.iter().map(|(k, _)| *k).collect();
    assert_eq!(points, vec![0, 2, 3, 4, 5, 6, 7, 9]);
}

#[test]
fn a_store_needs_a_read_write_range_that_covers_it() {
    // read-only: no store is allowed (the first one, at offset 0 of the item)
    let a = mutate(&ann("vListInitialiseItem"), "bytes[20] rw", "bytes[20] ro");
    let (first, rs, msg) = rejected("vListInitialiseItem", &a);
    assert_eq!((first, rs), (First::Instr(0), vec![(Rule::Store, Some(0))]));
    assert!(msg.contains("no borrowed read-write byte range"), "{msg}");
    // 4 bytes short: the store at 16 ends at 20
    let a = mutate(&ann("vListInitialiseItem"), "↦ bytes[20]", "↦ bytes[16]");
    let (first, rs, msg) = rejected("vListInitialiseItem", &a);
    assert_eq!((first, rs), (First::Instr(0), vec![(Rule::Store, Some(0))]));
    assert!(msg.contains("not known to end inside"), "{msg}");
    // the list: the stores at 4, 8, 12 are inside 16 bytes, the one at 16 (offset 0xc) is not
    let a = mutate(&ann("vListInitialise"), "↦ bytes[20]", "↦ bytes[16]");
    let (first, rs, _) = rejected("vListInitialise", &a);
    assert_eq!(
        (first, rs),
        (First::Instr(6), vec![(Rule::Store, Some(0xc))])
    );
    // the range starts after the pointer: p + 4 is the first byte, and the last store (offset 0,
    // the instruction at 0xe) is below it
    let a = mutate(&ann("vListInitialise"), "borrow p ↦", "borrow p + 4 ↦");
    let (first, rs, msg) = rejected("vListInitialise", &a);
    assert_eq!(first, First::Instr(7));
    assert_eq!(rs, vec![(Rule::Store, Some(0xe))]);
    assert!(msg.contains("at or above"), "{msg}");
}

#[test]
fn a_store_must_be_aligned() {
    for text in [
        mutate(&ann("vListInitialiseItem"), "#:   where  4 ∣ p\n", ""),
        mutate(&ann("vListInitialiseItem"), "4 ∣ p", "2 ∣ p"),
    ] {
        let (first, rs, msg) = rejected("vListInitialiseItem", &text);
        assert_eq!((first, rs), (First::Instr(0), vec![(Rule::Store, Some(0))]));
        assert!(msg.contains("multiple of 4"), "{msg}");
    }
}

#[test]
fn a_borrow_with_a_field_the_store_misses() {
    // unit U18b: a word field is in the profile, and the store at 16 misses the field at 0
    let a = mutate(
        &ann("vListInitialiseItem"),
        "bytes[20] rw",
        "bytes[20] rw {0: int(0)}",
    );
    assert!(run("vListInitialiseItem", &a).unwrap().outcome.accepted());
}

#[test]
fn a_witness_keeps_a_constant_range_off_the_code() {
    use nocompiler_typed::rv32::witness;
    // U15a: a read-only range with a constant base and length is a global, whose bytes may change
    // after every step; over the function's own code `Protected` cannot hold, and no witness exists
    let over = mutate(
        &ann("vListInitialise"),
        "borrow p ↦ bytes[20] rw",
        "borrow p ↦ bytes[20] rw, 1107341944 ↦ bytes[4] ro",
    );
    let c = run("vListInitialise", &over).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    let e = witness::find(&c.record, &c.code).unwrap_err();
    assert!(e.starts_with(witness::NONE_FOUND), "{e}");
    // the same range elsewhere (xTickCount's word) has one; a read-only range over a parameter is
    // not shared and may still meet the code
    let away = mutate(
        &ann("vListInitialise"),
        "borrow p ↦ bytes[20] rw",
        "borrow p ↦ bytes[20] rw, 1082167332 ↦ bytes[4] ro",
    );
    let c = run("vListInitialise", &away).unwrap();
    witness::find(&c.record, &c.code).unwrap();
    assert!(witness::const_range(&c.record.sig.borrow[1]));
    assert!(!witness::const_range(&c.record.sig.borrow[0]));
}

#[test]
fn a_witness_keeps_the_writable_range_apart() {
    use nocompiler_typed::rv32::witness;
    // the precondition puts the address on the function's own code (within 8 bytes of its start; a
    // single address is a pinned borrow, refused since U15a): the range it may write is the code, so
    // `Protected` cannot hold and no witness is found, though the record is accepted
    let a = mutate(
        &ann("vListInitialise"),
        "4 ∣ p",
        "4 ∣ p ∧ 1107341944 ≤ p ∧ p ≤ 1107341952",
    );
    let c = run("vListInitialise", &a).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    let e = witness::find(&c.record, &c.code).unwrap_err();
    assert!(e.starts_with(witness::NONE_FOUND), "{e}");
    assert!(e.contains("apart"), "{e}");
    // a precondition that leaves room: a lower bound inside the code makes the first value tried
    // (the least) overlap, and the search moves the range away
    let a = mutate(&ann("vListInitialise"), "4 ∣ p", "4 ∣ p ∧ 1107341944 ≤ p");
    let c = run("vListInitialise", &a).unwrap();
    let w = witness::find(&c.record, &c.code).unwrap();
    let p = w.vals.iter().find(|(x, _)| *x == 0).unwrap().1;
    assert!(p >= 1107341944 + 20 && p % 4 == 0, "{p}");
    // two read-write ranges that the precondition leaves free get different places
    let a = mutate(
        &ann("vListInitialiseItem"),
        "#:   where  4 ∣ p",
        "#:   where  4 ∣ p",
    )
    .replace("[p]", "[p, q]")
    .replace("in     a0: int(p)", "in     a0: int(p), a1: int(q)")
    .replace(
        "borrow p ↦ bytes[20] rw",
        "borrow p ↦ bytes[20] rw, q ↦ bytes[8] rw",
    );
    let c = run("vListInitialiseItem", &a).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    let w = witness::find(&c.record, &c.code).unwrap();
    let get = |v| w.vals.iter().find(|(x, _)| *x == v).map_or(0, |p| p.1);
    let (p, q) = (get(0), get(1));
    assert!(p + 20 <= q || q + 8 <= p, "p = {p}, q = {q}");
}

// ---- nc_qmul, nc_pixel_index ----

#[test]
fn nc_qmul_signatures_it_does_not_meet() {
    // `ensures false`: the return (parcel 7, offset 0xe)
    let a = mutate(&ann("nc_qmul"), "out  a0: int", "out  a0: int where false");
    let (first, rs, msg) = rejected("nc_qmul", &a);
    assert_eq!((first, rs), (First::Instr(7), vec![(Rule::Ret, Some(0xe))]));
    assert!(msg.contains("exit constraint"), "{msg}");
    // an `out` register the function never gives a type
    let a = mutate(&ann("nc_qmul"), "out  a0: int", "out  a0: int, a2: int");
    let (first, rs, msg) = rejected("nc_qmul", &a);
    assert_eq!((first, rs), (First::Instr(7), vec![(Rule::Ret, Some(0xe))]));
    assert!(msg.contains("a2"), "{msg}");
}

#[test]
fn nc_pixel_index_needs_its_join() {
    let a = mutate(
        &ann("nc_pixel_index"),
        "[at .Lnc_pixel_index_16]\n#: join\n",
        "",
    );
    match run("nc_pixel_index", &a) {
        Err(Failure::Record { rejects: rs, .. }) => {
            assert_eq!(rs.len(), 1, "{rs:?}");
            assert_eq!((rs[0].rule, rs[0].offset), (Rule::Annotation, Some(0x16)));
            assert!(rs[0].msg.contains("2 edges arrive here"), "{}", rs[0].msg);
            assert!(rs[0].msg.contains(".Lnc_pixel_index_16"), "{}", rs[0].msg);
        }
        other => panic!("{:?}", other.map(|c| c.outcome.rejects)),
    }
}

#[test]
fn nc_pixel_index_both_returns_are_checked() {
    // a0 = x on exit holds on neither path
    let a = mutate(
        &ann("nc_pixel_index"),
        "out  a0: int",
        "out  a0: int(r) where r = x",
    );
    let (first, rs, _) = rejected("nc_pixel_index", &a);
    assert_eq!(first, First::Instr(10));
    assert_eq!(rs, vec![(Rule::Ret, Some(0x14)), (Rule::Ret, Some(0x18))]);
}

// ---- annotations that make no record ----

fn record_error(name: &str, a: &str) -> (Rule, Option<usize>, String) {
    match run(name, a) {
        Err(Failure::Record { rejects: rs, .. }) => (rs[0].rule, rs[0].line, rs[0].msg.clone()),
        Err(Failure::Ann(e)) => (Rule::Annotation, Some(e.line), e.msg),
        other => panic!("{:?}", other.map(|c| c.outcome.rejects)),
    }
}

#[test]
fn annotation_errors_name_their_line() {
    let sum = ann("nc_sum");
    let line_of = |needle: &str| sum.lines().position(|l| l.contains(needle)).unwrap() + 1;
    // a label that is the middle of the 32-bit bne at offset 4
    let a = mutate(&sum, "[at .Lnc_sum_4]", "[at .Lnc_sum_6]");
    let (rule, line, msg) = record_error("nc_sum", &a);
    assert_eq!(
        (rule, line),
        (Rule::Annotation, Some(line_of("[at .Lnc_sum_4]")))
    );
    assert!(msg.contains("middle of a 32-bit instruction"), "{msg}");
    // an offset outside the function
    let a = mutate(&sum, "[at .Lnc_sum_4]", "[at .Lnc_sum_40]");
    let (_, _, msg) = record_error("nc_sum", &a);
    assert!(msg.contains("not an instruction of the function"), "{msg}");
    // a label of another function
    let a = mutate(&sum, "[at .Lnc_sum_4]", "[at .Lnc_qmul_4]");
    let (_, _, msg) = record_error("nc_sum", &a);
    assert!(msg.contains("neither nc_sum nor"), "{msg}");
    // a loop head without a measure
    let a = mutate(&sum, " decreases n − i", "");
    let (rule, line, msg) = record_error("nc_sum", &a);
    assert_eq!((rule, line), (Rule::Annotation, Some(line_of("inv [i]"))));
    assert!(msg.contains("decreases"), "{msg}");
    // an unknown variable
    let a = mutate(&sum, "a5: int(i)", "a5: int(j)");
    let (_, line, msg) = record_error("nc_sum", &a);
    assert_eq!(line, Some(line_of("inv [i]")));
    assert!(msg.contains("unknown variable 'j'"), "{msg}");
    // a kept register
    let a = mutate(&sum, "a4: int", "s0: int");
    let (_, _, msg) = record_error("nc_sum", &a);
    assert!(msg.contains("s0 cannot be annotated"), "{msg}");
    // 64-bit ranges
    let a = mutate(&sum, "in     a0: int(p)", "in     a0: u64(p)");
    let (_, _, msg) = record_error("nc_sum", &a);
    assert!(msg.contains("64-bit"), "{msg}");
    // `with` hints are not read
    let a = format!("{sum}\n[at .Lnc_sum_8]\n#: with x := 1\n");
    let (_, _, msg) = record_error("nc_sum", &a);
    assert!(msg.contains("with"), "{msg}");
    // the signature of another function
    let a = mutate(&sum, "fn nc_sum", "fn nc_other");
    let (_, line, msg) = record_error("nc_sum", &a);
    assert_eq!(line, Some(line_of("fn nc_sum")));
    assert!(msg.contains("nc_other"), "{msg}");
    // a syntax error in an annotation
    let a = mutate(&sum, "inv [i]", "inv [i");
    let (_, line, _) = record_error("nc_sum", &a);
    assert_eq!(line, Some(line_of("inv [i]")));
}

#[test]
fn not_a_function_of_the_image() {
    assert!(matches!(
        run("nc_nope", &ann("nc_sum")),
        Err(Failure::Elf(m)) if m.contains("no symbol named nc_nope")
    ));
    assert!(matches!(
        check_function(b"not an elf", "nc_sum", &ann("nc_sum")),
        Err(Failure::Elf(_))
    ));
}

/// The text audit `safe prove` runs before Lean sees the module: the accepted module passes, and
/// what could make a module claim more than the kernel proved does not.
#[test]
fn the_text_audit_of_a_proof_module() {
    use nocompiler_typed::rv32::{lean, witness};
    for name in ["nc_sum", "nc_qmul", "nc_pixel_index"] {
        let c = accepted(name);
        let w = witness::find(&c.record, &c.code).unwrap();
        let module =
            |c: &Checked| lean::module(&c.record, &c.code, &c.outcome, Some(&w), "RV32Prove.fn");
        let text = module(&c);
        assert_eq!(lean::audit(&text, &[], false), Ok(()), "{name}");
        // the real statements are there
        for t in [
            lean::MEETS_THEOREM,
            lean::CHK_THEOREM,
            lean::PRE_SAT_THEOREM,
            lean::PROVED_THEOREM,
        ] {
            assert!(text.contains(t), "{name}: {t}");
        }
        // a module without a witness has no `pre_sat`, so it is not one `safe prove` accepts
        let no_witness = lean::module(&c.record, &c.code, &c.outcome, None, "RV32Prove.fn");
        assert!(
            lean::audit(&no_witness, &[], false)
                .unwrap_err()
                .contains("pre_sat"),
            "{name}"
        );
        let bad = |from: &str, to: &str| {
            assert!(text.contains(from), "{from:?}");
            lean::audit(&text.replacen(from, to, 1), &[], false).unwrap_err()
        };
        assert!(bad("decide +kernel", "native_decide").contains("native_decide"));
        assert!(bad("fn.check_sound code T chk", "sorry").contains("sorry"));
        assert!(bad("fn.check_sound code T chk", "by admit").contains("admit"));
        assert!(bad("\ntheorem chk", "\naxiom bad : False\ntheorem chk").contains("axiom"));
        assert!(
            bad("\ntheorem chk", "\nunsafe def x := 1\ntheorem chk").contains("unsafe"),
            "{name}"
        );
        // another theorem, a weaker statement, a missing proof of chk
        assert!(
            bad(
                "\ntheorem chk",
                "\ntheorem extra : True := trivial\ntheorem chk"
            )
            .contains("other theorems")
        );
        assert!(bad("fn.entry T fn.sig", "fn.entry T Sig.empty").contains("meets"));
        // `pre_sat` weakened or dropped: another region, `True`, no theorem, another proof
        assert!(
            bad(
                "NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s",
                "NoCompiler.RV32.Entry [] fn.entry s"
            )
            .contains("pre_sat")
        );
        assert!(bad("(NoCompiler.RV32.Sig.spec fn.sig T).pre a s ∧", "True ∧").contains("pre_sat"));
        // `Protected` dropped: the premise of the machine theorem is no longer part of `pre_sat`
        assert!(
            bad(
                "NoCompiler.RV32.Protected code ((NoCompiler.RV32.Sig.spec fn.sig T).perm a s) :=",
                "True :="
            )
            .contains("pre_sat")
        );
        assert!(
            bad("theorem pre_sat", "theorem pre_sat_other").contains("pre_sat"),
            "{name}"
        );
        assert!(bad("fn.pre_sat code T chk wit", "sorry").contains("sorry"));
        assert!(bad("fn.pre_sat code T chk wit", "fn.pre_sat code T chk wit2").contains("pre_sat"));
        assert!(bad("⟨meets T, pre_sat T⟩", "⟨meets T, sorry⟩").contains("sorry"));
        assert!(
            bad(
                "Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig ∧",
                "True ∧"
            )
            .contains("proved")
        );
        assert!(bad("fn.check code = true", "fn.check code = false").contains("chk"));
        // a name that closes the comment cannot add text: the module names it only sanitized
        let mut c2 = accepted(name);
        c2.record.name = "x -/ axiom bad : False /- y".into();
        let t2 = module(&c2);
        assert_eq!(lean::audit(&t2, &[], false), Ok(()), "{name}: {t2}");
        assert!(!t2.contains("axiom bad"));
    }
}

/// The witness behind `pre_sat`: found for the three functions and for variants whose
/// entry constraint needs a value other than 0 or a stack position other than the first one tried
/// (`witness::check` is `Fn.satOk` in Rust); none for a precondition that cannot hold.
#[test]
fn a_witness_for_the_precondition() {
    use nocompiler_typed::rv32::witness;
    let sum = ann("nc_sum");
    for name in ["nc_sum", "nc_qmul", "nc_pixel_index"] {
        let c = accepted(name);
        let w = witness::find(&c.record, &c.code).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(
            w.ra,
            c.code.base.wrapping_add(2 * c.record.size as u32),
            "{name}"
        );
    }
    // a value no small number gives (found by bisection), a large one, a stack that the first
    // sp would hit (p in a short interval: one address is a pinned borrow, refused since U15a)
    for (what, text, vals, sp) in [
        (
            "p in an interval, n fixed",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ 123456 ≤ p ∧ p ≤ 123460 ∧ n = 77"),
            vec![(0, 123456), (1, 77)],
            None,
        ),
        (
            "p in the top of memory",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ 4000000000 ≤ p"),
            vec![(0, 4_000_000_000), (1, 0)],
            None,
        ),
        (
            "the stack meets the first sp",
            mutate(
                &mutate(
                    &sum,
                    "4 ∣ p",
                    "4 ∣ p ∧ 1082261000 ≤ p ∧ p ≤ 1082261004 ∧ n = 1000",
                ),
                "stack  0",
                "stack  16",
            ),
            vec![(0, 1_082_261_000), (1, 1000)],
            Some(16),
        ),
    ] {
        let c = run("nc_sum", &text).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        assert!(c.outcome.accepted(), "{what}");
        let w = witness::find(&c.record, &c.code).unwrap_or_else(|e| panic!("{what}: {e}"));
        assert_eq!(w.vals, vals, "{what}");
        if let Some(sp) = sp {
            assert_eq!(w.sp, sp, "{what}");
        }
    }
    // no witness: the Rust checker may accept the record, `pre_sat` cannot be stated for it
    let contradiction = ann("nc_sum_contradiction");
    assert!(contradiction.contains("0 < 0"));
    for (what, text) in [
        ("0 < 0", contradiction),
        (
            "range past the end",
            mutate(&sum, "4 ∣ p", "4 ∣ p ∧ 4 * n + p > 4294967296"),
        ),
        ("two values", mutate(&sum, "4 ∣ p", "4 ∣ p ∧ n = 3 ∧ n = 4")),
        ("p < 0", mutate(&sum, "4 ∣ p", "4 ∣ p ∧ p < 0")),
    ] {
        let c = run("nc_sum", &text).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        let e = witness::find(&c.record, &c.code).unwrap_err();
        assert!(e.starts_with(witness::NONE_FOUND), "{what}: {e}");
    }
}

// ---- stack frames (unit U8): the hand-written parcel sequences of lean/TypedTests/RV32Frame.lean ----

fn hand(name: &str, stack: u32) -> Checked {
    let code = frames::code(name).unwrap();
    check_code(code, name, &frames::ann(name, stack)).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[test]
fn a_frame_that_saves_and_restores_s0_and_ra_is_checked() {
    let c = hand("frame", 16);
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    // the record has the slots: after the two stores, one at sp0-4 (ra) and one at sp0-8 (s0)
    let slots = |k: usize| {
        c.record
            .types
            .iter()
            .find(|(j, _)| *j == k)
            .map(|(_, t)| t.slots.iter().map(|(c, _)| *c).collect::<Vec<_>>())
            .unwrap()
    };
    assert_eq!(slots(1), Vec::<i128>::new());
    assert_eq!(slots(2), vec![-4]);
    assert_eq!(slots(3), vec![-8, -4]);
    // sp is raised at parcel 8: the slots go
    assert_eq!(slots(9), Vec::<i128>::new());
}

#[test]
fn a_loop_that_reads_the_saved_slot_keeps_it_at_the_head() {
    let c = hand("frame_loop", 16);
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    assert_eq!(c.record.loops.len(), 1);
    let head = &c.record.types.iter().find(|(k, _)| *k == 3).unwrap().1;
    assert_eq!(
        head.slots.iter().map(|(c, _)| *c).collect::<Vec<_>>(),
        vec![-8]
    );
}

#[test]
fn the_frame_refusals() {
    for (name, stack, k, rule, part) in frames::REFUSED {
        let c = hand(name, *stack);
        assert_eq!(
            c.outcome.first,
            Some(First::Instr(*k)),
            "{name}: {:?}",
            c.outcome.rejects
        );
        let r = &c.outcome.rejects[0];
        assert_eq!(r.rule.as_str(), *rule, "{name}: {}", r.msg);
        assert_eq!(r.offset, Some(2 * *k as u32), "{name}");
        assert!(r.msg.contains(part), "{name}: {}", r.msg);
        // only the instruction the refusal names: no other fails but the ones after it (which
        // see the type the record gives)
        assert!(
            c.outcome
                .rejects
                .iter()
                .all(|r| r.offset >= Some(2 * *k as u32)),
            "{name}"
        );
    }
}

#[test]
fn the_slot_filter_alone_refuses_the_read_after_sp_is_lowered_again() {
    // `relower`: the load at parcel 4 is accepted (in the stack region, not below the current sp)
    // and only the return refuses
    let c = hand("relower", 16);
    assert!(c.outcome.rejects.iter().all(|r| r.rule == Rule::Ret));
    assert_eq!(c.outcome.rejects.len(), 1);
}

// ---- a closed set of functions (U9b) ----

const CALLEE: &str = "esp_system_get_time_resolution";

#[test]
fn stack_slot_misses_globals_but_has_no_fixed_order_relative_to_them() {
    let mut fns = vec![
        ("__retarget_lock_close", ann("__retarget_lock_close.libc")),
        ("_lock_close", ann("_lock_close.libc")),
    ];
    fns.extend(named(&[
        "vPortEnterCritical",
        "vPortExitCritical",
        "vPortClearInterruptMaskFromISR",
    ]));
    assert!(
        set_of(&fns)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    fns[1].1 = mutate(&fns[1].1, " ∨ 0x40809054 ≤ p", "");
    let (name, rule, offset, _) = set_refused(&fns);
    assert_eq!(
        (name.as_str(), rule, offset),
        ("__retarget_lock_close", Rule::Call, Some(8))
    );
}

#[test]
fn stack_handle_and_argument_counter_require_separate_valid_loans() {
    let root = "__retarget_lock_try_acquire_recursive";
    let mut fns = vec![
        (root, ann("__retarget_lock_try_acquire_recursive.slot")),
        (
            "_lock_try_acquire_recursive",
            ann("_lock_try_acquire_recursive.port"),
        ),
        ("lock_acquire_generic", ann("lock_acquire_generic.task")),
        (
            "xQueueTakeMutexRecursive",
            ann("xQueueTakeMutexRecursive.slot"),
        ),
        ("xQueueSemaphoreTake", ann("xQueueSemaphoreTake.slot")),
        (
            "xTaskGetCurrentTaskHandle",
            ann("xTaskGetCurrentTaskHandle.task"),
        ),
    ];
    fns.extend(named(&[
        "check_lock_nonzero",
        "xTaskGetSchedulerState",
        "vPortEnterCritical",
        "vPortExitCritical",
        "vPortClearInterruptMaskFromISR",
    ]));
    assert!(
        set_of(&fns)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    let original = fns[0].1.clone();
    for (from, to) in [
        ("bytes[4] rw", "bytes[4] ro"),
        ("bytes[4] rw", "bytes[3] rw"),
        (
            "56 ↦ bytes[12] ro {0: int(0)",
            "56 ↦ bytes[12] ro {0: int(1)",
        ),
    ] {
        fns[0].1 = mutate(&original, from, to);
        let (name, rule, offset, _) = set_refused(&fns);
        assert_eq!(
            (name.as_str(), rule, offset),
            (root, Rule::Call, Some(0x26))
        );
    }
}

#[test]
fn interrupt_descriptor_needs_the_last_word() {
    let root = "is_vect_desc_usable.constprop.0";
    let mut fns = named(&["esp_cpu_intr_get_desc", "intr_handler_get"]);
    fns.push((root, ann("is_vect_desc_usable.constprop.0.slice")));
    assert!(
        set_of(&fns)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    fns[2].1 = mutate(&fns[2].1, "bytes[16]", "bytes[15]");
    let (name, rule, offset, _) = set_refused(&fns);
    assert_eq!(
        (name.as_str(), rule, offset),
        (root, Rule::Load, Some(0x22))
    );
}

#[test]
fn exact_clock_division_checks_the_rom_remainder() {
    let caller = ann("get_flash_clock_divider.slice");
    let div = ann("div.slice.rom");
    let set = with_rom(
        &elf(),
        &[("get_flash_clock_divider", &caller), ("div", &div)],
        &[],
    )
    .unwrap();
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    let wrong = mutate(&div, "a1: int(0)", "a1: int(1)");
    let refused = with_rom(&elf(), &[("div", &wrong)], &[]).unwrap();
    assert!(
        refused
            .members
            .iter()
            .any(|m| m.outcome.rejects.iter().any(|r| r.rule == Rule::Ret))
    );
}

#[test]
fn pow5_table_copy_needs_all_four_output_words() {
    for name in ["__double_computePow5", "__double_computeInvPow5"] {
        let text = ann(&format!("{name}.digit"));
        assert!(run(name, &text).unwrap().outcome.accepted());
        let (_, rejects, _) = rejected(name, &mutate(&text, "bytes[16]", "bytes[15]"));
        assert!(rejects.iter().any(|(rule, _)| *rule == Rule::Store));
    }
}

fn set_of(fns: &[(&str, String)]) -> Result<SetChecked, SetError> {
    let pairs: Vec<(&str, &str)> = fns.iter().map(|(n, a)| (*n, a.as_str())).collect();
    check_set(&elf(), &pairs)
}

fn named(names: &[&'static str]) -> Vec<(&'static str, String)> {
    names.iter().map(|n| (*n, ann(n))).collect()
}

/// The first rejection of a set that is made and refused: (function, rule, byte offset, message).
fn set_refused(fns: &[(&str, String)]) -> (String, Rule, Option<u32>, String) {
    match set_of(fns) {
        Ok(s) => {
            let m = s
                .members
                .iter()
                .find(|m| !m.outcome.accepted())
                .expect("the set was accepted");
            let r = &m.outcome.rejects[0];
            (m.record.name.clone(), r.rule, r.offset, r.msg.clone())
        }
        Err((name, Failure::Record { rejects, .. })) => (
            name,
            rejects[0].rule,
            rejects[0].offset,
            rejects[0].msg.clone(),
        ),
        Err(e) => panic!("{e:?}"),
    }
}

#[test]
fn a_closed_set_is_checked_with_its_callee_after_its_callers() {
    // given callee first; the result lists the callers first (the order of `Prog.ok`)
    let s = set_of(&named(&[CALLEE, "realtime_getres", "monotonic_getres"])).unwrap();
    for m in &s.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }
    let order: Vec<&str> = s.members.iter().map(|m| m.record.name.as_str()).collect();
    assert_eq!(order.last(), Some(&CALLEE), "{order:?}");
    let get = |n: &str| s.members.iter().find(|m| m.record.name == n).unwrap();
    // each caller's table has the callee, with the callee's full region
    for n in ["realtime_getres", "monotonic_getres"] {
        let f = &get(n).record;
        assert_eq!(f.callees.len(), 1, "{n}");
        assert_eq!(f.callees[0].name, CALLEE);
        assert_eq!(f.callees[0].entry, 0x408002c4);
        assert_eq!(f.full_dom(), vec![(f.entry, 38), (0x408002c4, 6)], "{n}");
    }
    assert!(get(CALLEE).record.callees.is_empty());
    assert_eq!(s.image.segs.len(), 3);
    assert_eq!(s.image.overlap(), None);
    // a witness for each, in the image of all three: ra is outside every region
    for m in &s.members {
        let w = nocompiler_typed::rv32::witness::find_in(&m.record, &s.image)
            .unwrap_or_else(|e| panic!("{}: {e}", m.record.name));
        for (b, n) in m.record.full_dom() {
            assert!(u64::from(w.ra.wrapping_sub(b)) >= n, "{}", m.record.name);
        }
    }
}

#[test]
fn functions_that_call_nothing_make_a_set_of_their_own() {
    let s = set_of(&named(&["nc_sum", "nc_qmul"])).unwrap();
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    assert_eq!(s.members.len(), 2);
    assert!(s.members.iter().all(|m| m.record.callees.is_empty()));
}

#[test]
fn the_text_audit_of_a_set_module() {
    use nocompiler_typed::rv32::{lean, witness};
    let s = set_of(&named(&["realtime_getres", CALLEE])).unwrap();
    let ws: Vec<_> = s
        .members
        .iter()
        .map(|m| witness::find_in(&m.record, &s.image).unwrap())
        .collect();
    let parts: Vec<lean::Member> = s
        .members
        .iter()
        .zip(&ws)
        .map(|(m, w)| lean::Member {
            f: &m.record,
            witness: w,
        })
        .collect();
    let text = lean::set_module(&parts, &[], &s.image, "RV32Prove.set");
    assert_eq!(
        lean::audit_set(&text, &[vec![], vec![]], &[false; 2], &[]),
        Ok(())
    );
    // the module says which function calls which, through the table
    assert!(
        text.contains("callees := [(0x408002c4#32, sig_1, [(0x408002c4#32, 6)])]"),
        "{text}"
    );
    let bad = |from: &str, to: &str| {
        assert!(text.contains(from), "{from:?}");
        lean::audit_set(
            &text.replacen(from, to, 1),
            &[vec![], vec![]],
            &[false; 2],
            &[],
        )
        .unwrap_err()
    };
    assert!(bad("decide +kernel", "native_decide").contains("native_decide"));
    // the segments' disjointness, the checker and the loaded image are each needed
    assert!(bad("theorem disjoint", "theorem disjoint_other").contains("disjoint"));
    assert!(bad("code.Disjoint = true", "code.Disjoint = false").contains("disjoint"));
    assert!(bad("theorem loaded", "theorem loaded_other").contains("loaded"));
    assert!(bad("Prog.ok code prog = true", "Prog.ok code [] = true").contains("chk"));
    assert!(bad("Prog.sound code T prog chk fn_0", "sorry").contains("sorry"));
    // a weaker `Meets` for one function, a dropped `pre_sat`, another theorem
    assert!(
        bad(
            "fn_1.fullDom fn_1.entry T fn_1.sig",
            "fn_1.dom fn_1.entry T fn_1.sig"
        )
        .contains("meets_1")
    );
    assert!(
        bad(
            "⟨meets_0 T, pre_sat_0 T, loaded⟩",
            "⟨meets_0 T, sorry, loaded⟩"
        )
        .contains("sorry")
    );
    assert!(
        bad(
            "\ntheorem chk",
            "\ntheorem extra : True := trivial\ntheorem chk"
        )
        .contains("other theorems")
    );
    // one function's theorems are not another's: a module of two audited as one of three
    assert!(lean::audit_set(&text, &[vec![], vec![], vec![]], &[false; 3], &[]).is_err());
}

/// `realtime_getres` with the IRAM function it calls assumed (U9c), not in the set.
fn assuming_set() -> SetChecked {
    let rt = ann("realtime_getres");
    let callee = ann(CALLEE);
    nocompiler_typed::rv32::check_set_assuming(
        &elf(),
        &[("realtime_getres", rt.as_str())],
        &[(CALLEE, callee.as_str())],
    )
    .unwrap_or_else(|(n, _)| panic!("{n}: the set is refused"))
}

#[test]
fn an_assumed_callee_is_in_the_image_and_the_table_but_not_in_the_set() {
    let s = assuming_set();
    assert_eq!(s.members.len(), 1);
    assert!(s.members[0].outcome.accepted());
    assert_eq!(s.assumed.len(), 1);
    assert_eq!(
        s.assumed[0].show(),
        "esp_system_get_time_resolution@0x408002c4: fn esp_system_get_time_resolution [] out a0: int(1000) stack 0"
    );
    // the callee's bytes are a segment, apart from the caller's
    assert_eq!(s.image.segs.len(), 2);
    assert_eq!(s.image.overlap(), None);
    // the caller's table has it, with its own bytes as the region
    let c = &s.members[0].record.callees[0];
    assert_eq!(
        (c.name.as_str(), c.entry, c.dom.clone()),
        (CALLEE, 0x408002c4, vec![(0x408002c4, 6)])
    );
    // the same name as a function of the set is the closed set's business, not an assumption
    let rt = ann("realtime_getres");
    let callee = ann(CALLEE);
    let both = nocompiler_typed::rv32::check_set_assuming(
        &elf(),
        &[("realtime_getres", rt.as_str()), (CALLEE, callee.as_str())],
        &[(CALLEE, callee.as_str())],
    );
    assert!(matches!(both, Err((_, Failure::Assume { .. }))));
}

#[test]
fn the_text_audit_pins_the_assumption() {
    use nocompiler_typed::rv32::{lean, witness};
    let s = assuming_set();
    let w = witness::find_in(&s.members[0].record, &s.image).unwrap();
    let parts = [lean::Member {
        f: &s.members[0].record,
        witness: &w,
    }];
    let text = lean::set_module(&parts, &s.assumed, &s.image, "RV32Prove.set");
    assert_eq!(
        lean::audit_set(&text, &[vec![]], &[false; 1], &s.assumed),
        Ok(())
    );
    assert_eq!(text.matches(lean::ASSUME_HYP).count(), 3, "{text}");
    // the same text is not a module of a closed set, and a closed set's is not this
    assert!(lean::audit_set(&text, &[vec![]], &[false; 1], &[]).is_err());
    let bad = |from: &str, to: &str| {
        assert!(text.contains(from), "{from:?}");
        lean::audit_set(
            &text.replacen(from, to, 1),
            &[vec![]],
            &[false; 1],
            &s.assumed,
        )
        .unwrap_err()
    };
    // the hypothesis dropped from a theorem, or weakened
    assert!(bad(lean::ASSUME_HYP, "").contains("meets_0"));
    assert!(
        bad(
            "(hA : ∀ p ∈ assumed, NoCompiler.RV32.Meets code p.2.2 p.1 T p.2.1)",
            "(hA : ∀ p ∈ assumed, True)"
        )
        .contains("meets_0")
    );
    // the list of assumed callees and their signatures are as the checker wrote them
    assert!(bad("def assumed :", "def assumed_other :").contains("assumed"));
    assert!(
        bad(
            "asig_0, [(0x408002c4#32, 6)]",
            "asig_0, [(0x408002c4#32, 4)]"
        )
        .contains("assumed")
    );
    assert!(
        bad(
            "outRegs := [(10, (e (1000) []))]",
            "outRegs := [(10, (e (7) []))]"
        )
        .contains("asig_0")
    );
    // the checker uses the list, and the soundness lemma takes the hypothesis
    assert!(bad("Prog.okA code assumed prog", "Prog.okA code [] prog").contains("chk"));
    assert!(bad("Prog.soundA code T assumed hA prog chk fn_0", "sorry").contains("sorry"));
    assert!(bad("decide +kernel", "native_decide").contains("native_decide"));
}

#[test]
fn a_call_outside_the_set_is_refused_and_says_which_function() {
    let (name, rule, off, msg) = set_refused(&named(&["realtime_getres"]));
    assert_eq!(
        (name.as_str(), rule, off),
        ("realtime_getres", Rule::Call, Some(0x16))
    );
    assert!(msg.contains(CALLEE) && msg.contains("--function"), "{msg}");
    // the same for a function given to `check_function` alone
    assert!(matches!(
        run("monotonic_getres", &ann("monotonic_getres")),
        Err(Failure::Record { rejects, .. }) if rejects[0].rule == Rule::Call
    ));
}

#[test]
fn a_call_into_the_rom_is_refused() {
    // realtime_getres with its `auipc`/`jalr` pointing at 0x4000003c (the ROM's `ets_delay_us`):
    // auipc ra, 0xfdffa; jalr ra, 1934(ra)
    let mut code = nocompiler_rv::rv32_elf::function(&elf(), "realtime_getres").unwrap();
    code.halves[9..13].copy_from_slice(&[0xa097, 0xfdff, 0x80e7, 0x78e0]);
    let e = check_code(code, "realtime_getres", &ann("realtime_getres"))
        .err()
        .unwrap();
    let Failure::Record { rejects, .. } = e else {
        panic!("{e:?}")
    };
    assert_eq!(
        (rejects[0].rule, rejects[0].offset),
        (Rule::Call, Some(0x16))
    );
    assert!(rejects[0].msg.contains("ROM region"), "{}", rejects[0].msg);
    assert!(rejects[0].msg.contains("0x4000003c"), "{}", rejects[0].msg);
}

#[test]
fn a_call_the_rule_refuses_names_why() {
    let caller = ann("realtime_getres");
    let callee = ann(CALLEE);
    // the callee never returns
    let never = mutate(
        &callee,
        "#:   stack  0",
        "#:   ensures false\n#:   stack  0",
    );
    let (name, rule, off, msg) =
        set_refused(&[("realtime_getres", caller.clone()), (CALLEE, never)]);
    assert_eq!(
        (name.as_str(), rule, off),
        ("realtime_getres", Rule::Call, Some(0x16))
    );
    assert!(msg.contains("never returns"), "{msg}");
    // its stack is more than the caller has
    let big = mutate(&callee, "#:   stack  0", "#:   stack  32");
    let (_, rule, _, msg) = set_refused(&[("realtime_getres", caller.clone()), (CALLEE, big)]);
    assert_eq!(rule, Rule::Call);
    assert!(msg.contains("not known to fit"), "{msg}");
    // it asks for a parameter that no register of the caller has at the call
    let wants = mutate(
        &callee,
        "#: fn esp_system_get_time_resolution []\n",
        "#: fn esp_system_get_time_resolution [q]\n#:   in     a1: int(q)\n",
    );
    let (_, rule, _, msg) = set_refused(&[("realtime_getres", caller.clone()), (CALLEE, wants)]);
    assert_eq!(rule, Rule::Call);
    assert!(msg.contains("has no type"), "{msg}");
    // an entry constraint that does not follow: a0 is the caller's `p`, a multiple of 4
    let pre = mutate(
        &callee,
        "#: fn esp_system_get_time_resolution []\n",
        "#: fn esp_system_get_time_resolution [q]\n#:   in     a0: int(q)\n#:   where  q = 5\n",
    );
    let (_, rule, _, msg) = set_refused(&[("realtime_getres", caller.clone()), (CALLEE, pre)]);
    assert_eq!(rule, Rule::Call);
    assert!(msg.contains("entry constraint"), "{msg}");
    // a callee lent a range wider than the caller's (unit U22a; until then any buffer over a
    // parameter was refused, unit U15b): the caller's `p ↦ bytes[12] rw` does not hold 16 bytes
    let cap = mutate(
        &callee,
        "#: fn esp_system_get_time_resolution []\n",
        "#: fn esp_system_get_time_resolution [q]\n#:   in     a0: int(q)\n#:   borrow q ↦ bytes[16] ro\n",
    );
    let (_, rule, _, msg) = set_refused(&[("realtime_getres", caller), (CALLEE, cap)]);
    assert_eq!(rule, Rule::Call);
    assert!(
        msg.contains("no argument borrow of this function is known to hold it"),
        "{msg}"
    );
}

#[test]
fn a_set_names_each_function_once() {
    let e = set_of(&named(&["nc_sum", "nc_sum"])).err().unwrap();
    assert!(matches!(e, (_, Failure::Set(m)) if m.contains("twice")));
}

// ---- the arithmetic rules (unit U10): the hand-written programs of lean/TypedTests/RV32Arith.lean ----

fn arith_check(name: &str, ann_text: &str) -> Checked {
    let code = arith::code(name).unwrap();
    check_code(code, name, ann_text).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[test]
fn every_arithmetic_rule_gives_the_type_its_signature_claims() {
    for name in arith::NAMES {
        let c = arith_check(name, &arith::ann(name));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
    }
}

#[test]
fn a_claim_the_arithmetic_rules_do_not_give_is_refused_at_the_return() {
    for (name, from, to) in arith::REFUSED {
        let text = mutate(&arith::ann(name), from, to);
        let c = arith_check(name, &text);
        assert!(!c.outcome.accepted(), "{name}: {from} -> {to} was accepted");
        // the claim is about the exit, so only the return refuses (or, for the load, the load)
        let rule = c.outcome.rejects[0].rule;
        assert!(
            matches!(rule, Rule::Ret | Rule::Load),
            "{name}: {:?}: {}",
            rule,
            c.outcome.rejects[0].msg
        );
    }
}

// ---- backward edges into a tail (unit U16) ----

fn backtail_check(name: &str) -> Checked {
    check_code(backtail::code(name).unwrap(), name, &backtail::ann(name))
        .unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[test]
fn a_backward_edge_into_a_tail_needs_no_loop() {
    for (name, tails) in [
        ("back_tail", vec![vec![2]]),
        ("tail_chain", vec![vec![2], vec![2, 4, 5]]),
    ] {
        let c = backtail_check(name);
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
        assert_eq!(c.record.tails, tails, "{name}");
        // without the tails, the backward edges are a loop's and their targets are no loop heads
        let mut f = c.record.clone();
        f.tails.clear();
        let r = &f.check(&c.code).rejects[0];
        assert_eq!(r.rule, Rule::Rank, "{name}: {}", r.msg);
    }
}

#[test]
fn a_backward_edge_that_closes_a_cycle_needs_a_loop() {
    let c = backtail_check("loop_no_inv");
    assert!(c.record.tails.is_empty());
    let r = &c.outcome.rejects[0];
    assert_eq!((r.rule, r.offset), (Rule::Rank, Some(2)), "{}", r.msg);
    // no set of points called a tail lets the cycle through: the loop leaves a tail that holds
    // the head only, and a tail that holds the whole loop is not entered by the backward edge
    for tails in [
        vec![vec![0]],
        vec![vec![0, 1]],
        vec![vec![0, 1, 2]],
        vec![vec![0], vec![1]],
    ] {
        let mut f = c.record.clone();
        f.tails = tails.clone();
        let out = f.check(&c.code);
        assert!(!out.accepted(), "{tails:?}");
        assert_eq!(
            out.rejects[0].rule,
            Rule::Rank,
            "{tails:?}: {}",
            out.rejects[0].msg
        );
    }
}

// ---- dead types (unit U11): a path the entry constraint rules out ----

fn noreturn_check(name: &str, ann_text: &str) -> Result<Checked, Failure> {
    check_code(noreturn::code(name).unwrap(), name, ann_text)
}

/// The points of the record that have the type of a dead point.
fn dead_points(c: &Checked) -> Vec<usize> {
    c.record
        .types
        .iter()
        .filter(|(_, t)| t.is_bottom())
        .map(|(k, _)| *k)
        .collect()
}

#[test]
fn a_path_the_entry_constraint_rules_out_is_not_checked() {
    for (name, dead) in [
        ("dead_load", vec![1]),
        ("dead_join", vec![]),
        ("dead_call", vec![1, 2, 3]),
        ("dead_tail", vec![2, 3, 4]),
    ] {
        let c =
            noreturn_check(name, &noreturn::ann(name)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
        assert_eq!(dead_points(&c), dead, "{name}");
        // nothing is asked of the callee: no table
        assert!(c.record.callees.is_empty(), "{name}");
    }
}

#[test]
fn a_path_that_may_be_taken_is_checked() {
    for (name, from, to) in noreturn::REFUSED {
        let text = mutate(&noreturn::ann(name), from, to);
        let c = noreturn_check(name, &text).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(!c.outcome.accepted(), "{name}: {from} -> {to} was accepted");
        let r = &c.outcome.rejects[0];
        let want = if *name == "dead_load" {
            Rule::Load
        } else {
            Rule::Ret
        };
        assert_eq!(r.rule, want, "{name}: {}", r.msg);
    }
    // a live join without an annotation, and a live call to no function of a table: no record
    for (name, rule) in [("dead_join", Rule::Annotation), ("dead_call", Rule::Call)] {
        let text = mutate(
            &noreturn::ann(name),
            noreturn::NONZERO,
            "where  0 ≤ p ∧ p < 2^32",
        );
        match noreturn_check(name, &text) {
            Err(Failure::Record { rejects, .. }) => {
                assert_eq!(rejects[0].rule, rule, "{name}: {}", rejects[0].msg)
            }
            Err(e) => panic!("{name}: {e:?}"),
            Ok(c) => panic!("{name}: a record was made: {:?}", c.outcome.rejects),
        }
    }
}

#[test]
fn a_record_that_calls_a_live_point_dead_is_refused() {
    use nocompiler_typed::rv32::check::Ty;
    let c = noreturn_check("dead_load", &noreturn::ann("dead_load")).unwrap();
    let mut f = c.record;
    // the return (point 2) is reached by the taken edge, whose facts are satisfiable
    for (k, t) in f.types.iter_mut() {
        if *k == 2 {
            *t = Ty::bottom();
        }
    }
    let out = f.check(&c.code);
    assert_eq!(out.first, Some(First::Instr(0)), "{:?}", out.rejects);
    assert_eq!(out.rejects[0].rule, Rule::Edge, "{}", out.rejects[0].msg);
}

#[test]
fn check_lock_nonzero_calls_assert_func_only_on_a_dead_path() {
    let c = run("check_lock_nonzero", &ann("check_lock_nonzero")).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    // after the `bne` (point 0): the path to `jal __assert_func` (points 1 to 6); the `ret` (8) is live
    assert_eq!(dead_points(&c), vec![1, 2, 3, 4, 5, 6]);
    assert!(c.record.callees.is_empty());
    assert!(c.record.stops.is_empty());
    // `p ≠ 0` allows p = 2^32: the call is made; `__assert_func` is a stop (U20b), so the path is
    // live, ends there, and its frame must be in `stack`
    let ne = mutate(
        &ann("check_lock_nonzero"),
        "where  0 < p ∧ p < 2^32",
        "where  p ≠ 0",
    );
    let (_, rs, msg) = rejected("check_lock_nonzero", &ne);
    assert_eq!(rs[0], (Rule::Sp, Some(0x2)), "{msg}");
    let c = run("check_lock_nonzero", &mutate(&ne, "stack  0", "stack  16")).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    assert!(dead_points(&c).is_empty());
    assert_eq!(
        c.record.stops,
        vec![(0x4080_4036, "__assert_func".to_string())]
    );
}

// ---- tail calls (unit U12, docs/rv32/u12-tail.md) ----

/// The closed sets of real functions with tail calls: `c.j` to the next function, `c.j` and then
/// `auipc t1` + `jalr x0` (a chain of two), and a call followed by `jal x0` after the frame is torn
/// down.
const TAIL_SETS: &[&[&str]] = &[
    &["esp_efuse_check_errors", "esp_efuse_utility_check_errors"],
    &[
        "xPortCheckValidTCBMem",
        "xPortcheckValidStackMem",
        "xPortCheckValidListMem",
        "esp_ptr_byte_accessible",
    ],
    &[
        "flash_init_state",
        "spi_flash_init_chip_state",
        "mspi_timing_flash_tuning",
    ],
];

#[test]
fn a_tail_call_into_the_set_is_accepted_and_its_target_is_in_the_table() {
    for names in TAIL_SETS {
        let set = set_of(&named(names)).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
        for m in &set.members {
            assert!(
                m.outcome.accepted(),
                "{}: {:?}",
                m.record.name,
                m.outcome.rejects
            );
        }
        let table = |name: &str| -> Vec<String> {
            let m = set.members.iter().find(|m| m.record.name == name).unwrap();
            m.record.callees.iter().map(|c| c.name.clone()).collect()
        };
        match names[0] {
            "esp_efuse_check_errors" => {
                assert_eq!(table(names[0]), ["esp_efuse_utility_check_errors"])
            }
            "xPortCheckValidTCBMem" => {
                assert_eq!(table(names[0]), ["xPortCheckValidListMem"]);
                assert_eq!(table(names[1]), ["xPortCheckValidListMem"]);
                assert_eq!(table(names[2]), ["esp_ptr_byte_accessible"]);
            }
            _ => {
                let mut t = table(names[0]);
                t.sort();
                assert_eq!(t, ["mspi_timing_flash_tuning", "spi_flash_init_chip_state"]);
            }
        }
    }
}

#[test]
fn a_tail_call_outside_the_set_is_refused_and_says_which_function() {
    // alone, the tail call's target is not in the table, so the function never has `callees = []`
    // with an accepted tail call
    let (name, rule, off, msg) = set_refused(&named(&["xPortCheckValidTCBMem"]));
    assert_eq!(
        (name.as_str(), rule, off),
        ("xPortCheckValidTCBMem", Rule::Call, Some(0))
    );
    assert!(
        msg.contains("a tail call")
            && msg.contains("`xPortCheckValidListMem`")
            && msg.contains("--function"),
        "{msg}"
    );
    let (name, rule, off, msg) =
        set_refused(&named(&["xPortCheckValidTCBMem", "xPortCheckValidListMem"]));
    assert_eq!(
        (name.as_str(), rule, off),
        ("xPortCheckValidListMem", Rule::Call, Some(0x12))
    );
    assert!(msg.contains("`esp_ptr_byte_accessible`"), "{msg}");
}

#[test]
fn a_tail_call_whose_callee_does_not_give_this_functions_exit_is_refused() {
    // the callee's result is 0 or 1; this function claims it is 0
    let mut fns = named(TAIL_SETS[1]);
    fns[0].1 = mutate(&fns[0].1, "where 0 ≤ r ≤ 1", "where r = 0");
    let (name, rule, off, msg) = set_refused(&fns);
    assert_eq!(
        (name.as_str(), rule, off),
        ("xPortCheckValidTCBMem", Rule::Call, Some(0))
    );
    assert!(
        msg.contains("exit constraint") && msg.contains("must follow from the callee's"),
        "{msg}"
    );
}

#[test]
fn a_tail_call_whose_callee_needs_more_stack_is_refused() {
    let mut fns = named(&[
        "xPortCheckValidTCBMem",
        "xPortCheckValidListMem",
        "esp_ptr_byte_accessible",
    ]);
    fns[1].1 = mutate(&fns[1].1, "#:   stack 0", "#:   stack 16");
    let (name, rule, off, msg) = set_refused(&fns);
    assert_eq!(
        (name.as_str(), rule, off),
        ("xPortCheckValidTCBMem", Rule::Call, Some(0))
    );
    assert!(
        msg.contains("`stack 16`") && msg.contains("`stack 0`"),
        "{msg}"
    );
}

#[test]
fn a_tail_call_into_the_rom_is_refused() {
    // multi_heap_aligned_alloc_offs: `auipc t1` + `jalr x0` to 0x40000498, a ROM function
    let text = "#: fn multi_heap_aligned_alloc_offs [p]\n#:   in a0: int(p)\n#:   stack 0\n";
    let rejects = match run("multi_heap_aligned_alloc_offs", text) {
        Ok(c) => c.outcome.rejects,
        Err(Failure::Record { rejects, .. }) => rejects,
        Err(e) => panic!("{e:?}"),
    };
    assert_eq!((rejects[0].rule, rejects[0].offset), (Rule::Call, Some(4)));
    assert!(
        rejects[0].msg.contains("a tail call") && rejects[0].msg.contains("ROM region"),
        "{}",
        rejects[0].msg
    );
}

/// `flash_init_state`'s parcels with `patch` applied at parcel `at`, checked with its two callees
/// in its table (the record builder's table, as `check_set` makes it).
fn flash_variant(at: usize, patch: &[u16]) -> Vec<nocompiler_typed::rv32::check::Reject> {
    use nocompiler_typed::rv32::{ann as ann_, check::Callee, infer};
    let elf = elf();
    let mut code = nocompiler_rv::rv32_elf::function(&elf, "flash_init_state").unwrap();
    code.halves[at..at + patch.len()].copy_from_slice(patch);
    let callees: Vec<Callee> = ["spi_flash_init_chip_state", "mspi_timing_flash_tuning"]
        .iter()
        .map(|n| {
            let c = nocompiler_rv::rv32_elf::function(&elf, n).unwrap();
            let a = ann_::parse(&ann(n), n).unwrap();
            Callee {
                name: n.to_string(),
                entry: c.base,
                sig: infer::signature(n, &a).unwrap(),
                dom: vec![(c.base, 2 * c.halves.len() as u64)],
                stops: Vec::new(),
                keeps: None,
            }
        })
        .collect();
    let a = ann_::parse(&ann("flash_init_state"), "flash_init_state").unwrap();
    match infer::build_in(&code, "flash_init_state", &a, callees, Default::default()) {
        Ok(f) => f.check(&code).rejects,
        Err(rejects) => rejects,
    }
}

#[test]
fn a_tail_call_before_the_frame_is_torn_down_is_refused() {
    assert!(flash_variant(0, &[0x1141]).is_empty(), "the original");
    // `addi sp, sp, 16` replaced by `c.nop`: sp is still `sp0 - 16` at the jump
    let r = flash_variant(4, &[0x0001]);
    assert_eq!((r[0].rule, r[0].offset), (Rule::Call, Some(0xa)), "{r:?}");
    assert!(
        r[0].msg.contains("sp is") && r[0].msg.contains("frame must be torn down"),
        "{}",
        r[0].msg
    );
    // `lw ra, 12(sp)` replaced by `c.nop`: ra is what the call left
    let r = flash_variant(3, &[0x0001]);
    assert_eq!((r[0].rule, r[0].offset), (Rule::Call, Some(0xa)), "{r:?}");
    assert!(r[0].msg.contains("ra has no type"), "{}", r[0].msg);
}

#[test]
fn a_failed_load_is_reported_before_asking_for_a_join() {
    let name = "spi_flash_hal_program_page";
    let (_, rule, off, msg) = set_refused(&[(name, format!("#: fn {name} [] stack 0"))]);
    assert_eq!((rule, off), (Rule::Load, Some(4)));
    assert!(msg.contains("a0 has no type"), "{msg}");
}

#[test]
fn the_seek_callback_needs_a_writable_errno_word() {
    let name = "_lseek_r";
    let text = mutate(&ann(name), "bytes[4] rw", "bytes[4] ro");
    let (who, rule, offset, msg) = set_refused(&[(name, text), ("__errno", ann("__errno"))]);
    assert_eq!(who, name);
    assert_eq!((rule, offset), (Rule::Store, Some(0x1a)), "{msg}");

    let caller = mutate(&ann("lseek"), "bytes[4] rw", "bytes[4] ro");
    let (who, rule, offset, msg) = set_refused(&[
        ("lseek", caller),
        (name, ann(name)),
        ("__errno", ann("__errno")),
    ]);
    assert_eq!(who, "lseek");
    assert_eq!((rule, offset), (Rule::Call, Some(8)), "{msg}");
    assert!(msg.contains("lent bytes"), "{msg}");
}

#[test]
fn a_missing_seek_callee_reports_the_shared_entry_names() {
    let (_, rule, offset, msg) = set_refused(&[("lseek", ann("lseek"))]);
    assert_eq!((rule, offset), (Rule::Call, Some(8)), "{msg}");
    assert!(
        msg.contains("syscall_not_implemented") && msg.contains("_lseek_r"),
        "{msg}"
    );
}

#[test]
fn an_indirect_call_with_an_unsupported_link_register_is_refused() {
    // Replace the final tail jump with jalr t0, 0(a1).
    let r = flash_variant(5, &[0x82e7, 0x0005]);
    assert_eq!(
        (r[0].rule, r[0].offset),
        (Rule::Profile, Some(0xa)),
        "{r:?}"
    );
    assert!(
        r[0].msg.contains("jalr t0") && r[0].msg.contains("link register"),
        "{r:?}"
    );
}

#[test]
fn rom_uart_reports_the_unsupported_link_register_before_asking_for_a_join() {
    let result = with_rom(
        &elf(),
        &[(
            "rom:uart_tx_one_char",
            "#: partial fn uart_tx_one_char\n#: stack 208",
        )],
        &[],
    );
    let Err((_, Failure::Record { rejects, .. })) = result else {
        panic!("expected a record rejection");
    };
    let r = &rejects[0];
    assert_eq!((r.rule, r.offset), (Rule::Profile, Some(0)), "{r:?}");
    assert!(
        r.msg.contains("jal t0") && r.msg.contains("link register"),
        "{r:?}"
    );
}

#[test]
fn short_rom_memset_checks_the_whole_dispatch() {
    let a = ann("memset.short.rom");
    let check = |text: &str| with_rom(&elf(), &[("rom:memset", text)], &[]);
    let set = check(&a).unwrap();
    assert!(set.members[0].outcome.accepted());
    for (from, to, rule, offset) in [
        ("bytes[15]", "bytes[14]", Rule::Store, 0x3a),
        ("≤ 15", "≤ 16", Rule::Call, 0x96),
        ("a4: int(d)", "a4: int(d + 1)", Rule::Edge, 0x36),
    ] {
        let bad = mutate(&a, from, to);
        let rejects = match check(&bad) {
            Ok(set) => set.members.into_iter().next().unwrap().outcome.rejects,
            Err((_, Failure::Record { rejects, .. })) => rejects,
            Err(e) => panic!("{e:?}"),
        };
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == rule && r.offset == Some(offset)),
            "{rejects:?}"
        );
    }
}

#[test]
fn unrestricted_rom_memset_still_rejects_the_linked_indirect_call() {
    let result = with_rom(&elf(), &[("rom:memset", "#: fn memset [] stack 0")], &[]);
    let Err((_, Failure::Record { rejects, .. })) = result else {
        panic!("expected a record rejection");
    };
    let r = &rejects[0];
    assert_eq!((r.rule, r.offset), (Rule::Call, Some(0x96)), "{r:?}");
    assert!(
        r.msg.contains("indirect call") && r.msg.contains("a3"),
        "{r:?}"
    );
}

#[test]
fn a_register_jump_does_not_imply_an_external_target() {
    let name = "spi_flash_chip_generic_read_reg";
    let text = "#: fn spi_flash_chip_generic_read_reg [c,h,t,f]
#:   in a0: int(c), a2: int
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(f)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64";
    let (_, rule, off, msg) = set_refused(&[(name, text.to_owned())]);
    assert_eq!((rule, off), (Rule::Call, Some(8)));
    assert!(msg.contains("indirect jump") && msg.contains("a5"), "{msg}");
    assert!(!msg.contains("out of the function"), "{msg}");

    let fixed = text
        .replace("t,f]", "t]")
        .replace("int(f)", "int(0x4200626e)");
    let internal = fixed.replace("0x4200626e", "0x40806394");
    let (_, rule, off, msg) = set_refused(&[(name, internal)]);
    // A known internal destination now goes through the ordinary edge rules.
    assert_eq!((rule, off), (Rule::Rank, Some(8)), "{msg}");
    assert!(!msg.contains("tail call"), "{msg}");

    let (_, rule, off, msg) = set_refused(&[(name, fixed), ("nc_qmul", ann("nc_qmul"))]);
    assert_eq!((rule, off), (Rule::Call, Some(8)));
    assert!(
        msg.contains("nc_qmul") && msg.contains("callee table"),
        "{msg}"
    );
    assert!(!msg.contains("not in the closed set"), "{msg}");
    assert!(!msg.contains("--function"), "{msg}");
    assert!(
        msg.contains("[at .Lspi_flash_chip_generic_read_reg_8]")
            && msg.contains("#: target 0x4200626e"),
        "{msg}"
    );

    let target = text
        .replace("t,f]", "t]")
        .replace("int(f)", "int(0x40000498)");
    let set = with_rom(&elf(), &[(name, &target)], &[]).unwrap();
    let r = &set.members[0].outcome.rejects[0];
    assert_eq!((r.rule, r.offset), (Rule::Call, Some(8)), "{r:?}");
    assert!(
        r.msg.contains("0x40000498") && !r.msg.contains("--rom"),
        "{r:?}"
    );
}

const INDIRECT_TAIL: &str = "spi_flash_chip_generic_read_reg";
const INDIRECT_TAIL_SIG: &str = "#: fn spi_flash_chip_generic_read_reg [c,h,t,x]
#:   in a0: int(c), a1: int(x)
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(0x4200626e)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64";

fn indirect_tail(target: &str) -> String {
    format!("{INDIRECT_TAIL_SIG}\n[at .L{INDIRECT_TAIL}_8]\n#: target {target}")
}

const INDIRECT_CALL: &str = "spiflash_end_default";
const INDIRECT_CALL_TARGET: &str = "esp_system_get_time_resolution";
const INDIRECT_CALL_ANN: &str = "#: fn spiflash_end_default [c,h,x]
#:   in a0: int(c), a1: int(x)
#:   borrow c ↦ bytes[16] ro {8: int(h)}
#:   borrow h ↦ bytes[8] ro {4: int(0x408002c4)}
#:   where 4 ∣ c ∧ 4 ∣ h
#:   stack 32
[at .Lspiflash_end_default_4]
#: join a1: int
[at .Lspiflash_end_default_14]
#: target esp_system_get_time_resolution
#: join
[at .Lspiflash_end_default_1c]
#: join";

#[test]
fn target_can_still_begin_a_constraint_continuation() {
    let text = "#: fn nc_qmul [target, y]
#: in a0: int(target), a1: int(y)
#: where
#:   target ≤ 5
#: out a0: int
#: stack 0";
    let set = check_set(&elf(), &[("nc_qmul", text)]).unwrap();
    assert!(set.members[0].outcome.accepted());
    let a = nocompiler_typed::rv32::ann::parse(
        "#: fn f []\n[at .Lf_4]\n#: join [target] a0: int(target) where\n#: target ≤5\n#: target callee", "f"
    ).unwrap();
    assert!(a.blocks[0].annots[0].text.ends_with("where target ≤5"));
    assert_eq!(a.targets[&4].text, "callee");
}

#[test]
fn an_indirect_target_supplies_a_closed_set_edge() {
    let elf = elf();
    let qmul = ann("nc_qmul");
    for target in ["nc_qmul", "0x4200626e"] {
        // The pointer value may be odd. A jalr clears that bit before comparing.
        let caller = mutate(&indirect_tail(target), "int(0x4200626e)", "int(0x4200626f)");
        let set = check_set(&elf, &[(INDIRECT_TAIL, &caller), ("nc_qmul", &qmul)]).unwrap();
        assert_eq!(set.members[0].record.name, INDIRECT_TAIL);
        assert_eq!(set.members[0].record.callees[0].name, "nc_qmul");
        assert_eq!(set.members[1].record.name, "nc_qmul");
        for member in set.members {
            assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
        }
    }
}

#[test]
fn a_regular_indirect_call_may_have_a_join_and_a_target() {
    let set = check_set(
        &elf(),
        &[
            (INDIRECT_CALL, INDIRECT_CALL_ANN),
            (INDIRECT_CALL_TARGET, &ann(INDIRECT_CALL_TARGET)),
        ],
    )
    .unwrap();
    assert_eq!(set.members[0].record.callees[0].name, INDIRECT_CALL_TARGET);
    for member in set.members {
        assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
    }
}

#[test]
fn an_indirect_edge_propagates_the_callees_stops() {
    let callee = "xTaskGetIdleTaskHandleForCore";
    let caller = mutate(
        &mutate(&indirect_tail(callee), "0x4200626e", "0x4200c7e4"),
        "4 ∣ t\n#:   stack 64",
        "4 ∣ t
#:     ∧ c + 4 ≤ 0x40809004 ∧ h + 4 ≤ 0x40809004 ∧ t + 28 ≤ 0x40809004
#:   global xIdleTaskHandle ro
#:   stack 64",
    );
    let set = check_set(&elf(), &[(INDIRECT_TAIL, &caller), (callee, &ann(callee))]).unwrap();
    for member in &set.members {
        assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
    }
    assert_eq!(set.members[0].record.stops, set.members[1].record.stops);
    assert_eq!(set.members[0].record.stops[0].1, "__assert_func");
}

#[test]
fn an_indirect_target_must_agree_with_the_register_type() {
    let qmul = ann("nc_qmul");
    let caller = indirect_tail("nc_qmul");
    let nonconstant = mutate(
        &mutate(&caller, "[c,h,t,x]", "[c,h,t,x,f]"),
        "int(0x4200626e)",
        "int(f)",
    );
    for (caller, why) in [
        (
            mutate(&caller, "int(0x4200626e)", "int(0x42000000)"),
            "0x42000000",
        ),
        (nonconstant, "not a known constant"),
    ] {
        let (_, rule, off, msg) =
            set_refused(&[(INDIRECT_TAIL, caller), ("nc_qmul", qmul.clone())]);
        assert_eq!((rule, off), (Rule::Call, Some(8)));
        assert!(
            msg.contains("designates 0x4200626e") && msg.contains(why),
            "{msg}"
        );
    }
}

#[test]
fn an_indirect_target_cannot_be_unused_or_discover_an_assumption() {
    use nocompiler_typed::rv32::check_set_assuming;

    let elf = elf();
    let qmul = ann("nc_qmul");
    let caller = indirect_tail("nc_qmul");
    let error = ann_error(check_set(&elf, &[(INDIRECT_TAIL, &caller)]));
    assert!(error.contains("not an entry of the closed set"), "{error}");
    let error = ann_error(check_set_assuming(
        &elf,
        &[(INDIRECT_TAIL, &caller)],
        &[("nc_qmul", &qmul)],
    ));
    assert!(error.contains("`--assume` cannot supply it"), "{error}");
    let error = ann_error(check_set_assuming(
        &elf,
        &[(INDIRECT_TAIL, INDIRECT_TAIL_SIG)],
        &[(
            "nc_qmul",
            &format!("{qmul}\n[at nc_qmul]\n#: target nc_qmul"),
        )],
    ));
    assert!(error.contains("in an `--assume` annotation"), "{error}");

    // The first branch of spiflash_end_default takes the return when the field is zero.
    let dead = mutate(INDIRECT_CALL_ANN, "{8: int(h)}", "{8: int(0)}");
    let error = check_set(
        &elf,
        &[
            (INDIRECT_CALL, &dead),
            (INDIRECT_CALL_TARGET, &ann(INDIRECT_CALL_TARGET)),
        ],
    )
    .err()
    .unwrap();
    assert!(matches!(error, (_, Failure::Record { rejects, .. })
        if rejects[0].offset == Some(0x14) && rejects[0].msg.contains("unreachable")));
}

#[test]
fn an_indirect_target_must_name_an_eligible_site_and_callee() {
    let elf = elf();
    let caller = indirect_tail("nc_qmul");
    for (name, text, why) in [
        (
            INDIRECT_TAIL,
            mutate(&caller, "_8]", "_9]"),
            "start of an unresolved indirect call",
        ),
        (
            INDIRECT_TAIL,
            mutate(&caller, "_8]", "_ff]"),
            "start of an unresolved indirect call",
        ),
        (
            INDIRECT_TAIL,
            format!("{caller}\n#: target nc_qmul"),
            "second `target`",
        ),
        (
            INDIRECT_TAIL,
            indirect_tail("abort"),
            "cannot designate the stop",
        ),
        (INDIRECT_TAIL, indirect_tail("0x4200626f"), "odd address"),
        (
            INDIRECT_TAIL,
            indirect_tail("0x100000000"),
            "not a 32-bit hexadecimal address",
        ),
        (
            INDIRECT_TAIL,
            indirect_tail("esp_flash_default_host"),
            "symbols are named",
        ),
        (
            "flash_init_state",
            format!(
                "{}\n[at .Lflash_init_state_4]\n#: target nc_qmul",
                ann("flash_init_state")
            ),
            "instruction scan already found",
        ),
        (
            "nc_qmul",
            format!("{}\n[at .Lnc_qmul_e]\n#: target nc_qmul", ann("nc_qmul")),
            "other than `ret`",
        ),
        (
            "realtime_getres",
            format!(
                "{}\n[at .Lrealtime_getres_16]\n#: target nc_qmul",
                ann("realtime_getres")
            ),
            "instruction scan already found",
        ),
    ] {
        let error = ann_error(check_set(&elf, &[(name, &text)]));
        assert!(error.contains(why), "{error}");
    }
    let caller = indirect_tail(INDIRECT_TAIL);
    let error = check_set(&elf, &[(INDIRECT_TAIL, &caller)]).err().unwrap();
    assert!(matches!(error, (_, Failure::Set(msg)) if msg.contains("cycle")));
}

#[test]
fn an_indirect_poll_target_does_not_authorize_the_preceding_mspi_store() {
    // The +64 word matches the initial esp_flash_default_host table at
    // 0x40807704. The entry contract must supply it, even on a mutable host.
    let caller = "spi_flash_hal_resume";
    let callee = "spi_flash_hal_poll_cmd_done";
    let text = "#: partial fn spi_flash_hal_resume [p,t]
#:   in a0: int(p)
#:   borrow p ↦ bytes[8] ro {0: int(t), 4: int(0x60003000)}
#:   borrow t ↦ bytes[68] ro {64: int(0x408024d2)}
#:   where 4 ∣ p ∧ 4 ∣ t
#:   stack 0
[at .Lspi_flash_hal_resume_12]
#: target spi_flash_hal_poll_cmd_done";
    let set = check_set(&elf(), &[(caller, text), (callee, &ann(callee))]).unwrap();
    let resume = &set.members[0];
    assert_eq!(resume.record.callees[0].name, callee);
    assert!(set.members[1].outcome.accepted());
    let site = 0x12 / 2;
    let ty = resume
        .record
        .ty_at(site)
        .expect("type at the indirect jump");
    assert!(!ty.is_bottom() && !resume.record.dead(ty));
    resume.record.instr(&resume.code, site).unwrap();
    assert_eq!(
        resume.outcome.rejects.len(),
        1,
        "{:?}",
        resume.outcome.rejects
    );
    let r = &resume.outcome.rejects[0];
    assert_eq!((r.rule, r.offset), (Rule::Store, Some(0xa)), "{r:?}");
    assert!(r.msg.contains("MSPI1"), "{r:?}");

    // Keep the declared callee, but point the table past its entry.
    let wrong = mutate(text, "0x408024d2", "0x408024d4");
    let (name, rule, offset, msg) = set_refused(&[(caller, wrong), (callee, ann(callee))]);
    assert_eq!(name, caller);
    assert_eq!((rule, offset), (Rule::Call, Some(0x12)), "{msg}");
    assert!(
        msg.contains("0x408024d2") && msg.contains("0x408024d4"),
        "{msg}"
    );
}

#[test]
fn an_indirect_rom_target_can_use_a_stub_of_a_closed_member() {
    let elf = elf();
    let callee = "rom:Cache_Get_Line_Size";
    let imp = ann("Cache_Get_Line_Size");
    let missing = indirect_tail("0x40000614");
    let msg = ann_error(with_rom(&elf, &[(INDIRECT_TAIL, &missing)], &[]));
    assert!(
        msg.contains("--function")
            && msg.contains("Cache_Get_Line_Size")
            && !msg.contains("--assume"),
        "{msg}"
    );
    for (target, addr, stubs) in [
        (
            "rom:__call_Cache_Get_Line_Size",
            "0x40000614",
            &["__call_Cache_Get_Line_Size"][..],
        ),
        (callee, "0x4002ae14", &[][..]),
    ] {
        let caller = mutate(&indirect_tail(target), "0x4200626e", addr);
        let set = with_rom(&elf, &[(INDIRECT_TAIL, &caller), (callee, &imp)], &[]).unwrap();
        assert_eq!(set.stubs, stubs);
        for member in set.members {
            assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
        }
        let error = ann_error(with_rom(
            &elf,
            &[(INDIRECT_TAIL, &caller)],
            &[(callee, &imp)],
        ));
        assert!(error.contains("`--assume` cannot supply it"), "{error}");
    }
}

#[test]
fn a_tail_call_through_a_register_of_unknown_value_is_refused() {
    // `jal x0, mspi_timing_flash_tuning` replaced by `jalr x0, 0(a1)`
    let r = flash_variant(5, &[0x8067, 0x0005]);
    assert_eq!((r[0].rule, r[0].offset), (Rule::Call, Some(0xa)), "{r:?}");
    assert!(
        r[0].msg.contains("a tail call") && r[0].msg.contains("has no type"),
        "{}",
        r[0].msg
    );
}

// ---- comparison branches (unit U13): the facts of `bltu`, `bgeu`, `blt`, `bge` ----

fn cmp_check(name: &str, ann_text: &str) -> Result<Checked, Failure> {
    check_code(cmp::code(name).unwrap(), name, ann_text)
}

#[test]
fn comparison_branches_give_the_facts_their_paths_rely_on() {
    for name in cmp::NAMES {
        let c = cmp_check(name, &cmp::ann(name)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
        // the `lw` (parcel 3) of a `cmp_*` program is on the path the comparison rules out; the
        // `bounds_*` programs have no dead point, their load is in range
        let dead = if name.starts_with("cmp_") {
            vec![3]
        } else {
            vec![]
        };
        assert_eq!(dead_points(&c), dead, "{name}");
    }
}

#[test]
fn a_comparison_that_does_not_rule_the_path_out_is_refused() {
    for (name, to) in cmp::REFUSED {
        let text = mutate(&cmp::ann(name), cmp::pre(name), to);
        let c = cmp_check(name, &text).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(!c.outcome.accepted(), "{name}: {to} was accepted");
        let r = &c.outcome.rejects[0];
        // the `lw` of `cmp_*` and the `lbu` of `bounds_*` are both at byte 6
        assert_eq!(
            (r.rule, r.offset),
            (Rule::Load, Some(6)),
            "{name}: {to}: {}",
            r.msg
        );
        assert!(dead_points(&c).is_empty(), "{name}: {to}");
    }
}

// ---- CSR instructions (unit U19b) ----

fn csr_check(name: &str, ann_text: &str) -> Checked {
    check_code(csr::code(name).unwrap(), name, ann_text).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[test]
fn a_csr_of_the_read_table_may_be_read() {
    for name in csr::NAMES {
        let c = csr_check(name, &csr::ann(name));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
    }
}

#[test]
fn a_csr_read_gives_nothing_more_than_a_fresh_word() {
    for (name, from, to, rule, at) in csr::REFUSED {
        let c = csr_check(name, &mutate(&csr::ann(name), from, to));
        assert!(!c.outcome.accepted(), "{name}: {to} was accepted");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule.as_str(), r.offset),
            (*rule, Some(*at)),
            "{name}: {to}: {}",
            r.msg
        );
    }
}

#[test]
fn a_csr_instruction_outside_the_tables_is_refused() {
    for (name, rule, part) in csr::REFUSED_CODE {
        let c = csr_check(name, &csr::ann(name));
        assert_eq!(c.outcome.first, Some(First::Instr(0)), "{name}");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule.as_str(), r.offset),
            (*rule, Some(0)),
            "{name}: {}",
            r.msg
        );
        assert!(r.msg.contains(part), "{name}: {}", r.msg);
    }
}

#[test]
fn a_real_csr_write_outside_the_write_table_is_refused() {
    // rv_core_critical_regs_save (0x40801030) starts with `csrw mscratch, t0`; a `join` after each
    // refused instruction makes the record, and the first refusal is the CSR write
    let mut a = String::from("#: fn rv_core_critical_regs_save []\n#:   stack  0\n");
    for off in [
        "4", "9e", "a2", "a6", "aa", "ae", "b2", "b6", "ba", "be", "c2", "ca", "d0", "dc", "e2",
        "e6", "ea", "ee",
    ] {
        a.push_str(&format!(
            "\n[at .Lrv_core_critical_regs_save_{off}]\n#: join\n"
        ));
    }
    let (first, rs, msg) = rejected("rv_core_critical_regs_save", &a);
    assert_eq!(first, First::Instr(0));
    assert_eq!(rs[0], (Rule::Profile, Some(0)));
    assert!(
        msg.contains("writes CSR 0x340, which is not in csrWrite"),
        "{msg}"
    );
    // its reads of mcause, mtval, mie, mip and mepc are outside csrRead
    let c = run("rv_core_critical_regs_save", &a).unwrap();
    for csr in ["0x342", "0x343", "0x304", "0x344", "0x341"] {
        assert!(
            c.outcome.rejects.iter().any(|r| r
                .msg
                .contains(&format!("reads CSR {csr}, which is not in csrRead"))),
            "{csr}"
        );
    }
}

// ---- loads from the peripheral window (unit U14b) ----

fn io_check(name: &str, ann_text: &str) -> Checked {
    check_code(io::code(name).unwrap(), name, ann_text).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[test]
fn a_word_of_the_peripheral_window_may_be_read() {
    for name in io::NAMES {
        let c = io_check(name, &io::ann(name));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
    }
}

#[test]
fn a_read_of_the_window_gives_nothing_more_than_a_fresh_word() {
    for (name, from, to, rule, at) in io::REFUSED {
        let c = io_check(name, &mutate(&io::ann(name), from, to));
        assert!(!c.outcome.accepted(), "{name}: {to} was accepted");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule.as_str(), r.offset),
            (*rule, Some(*at)),
            "{name}: {to}: {}",
            r.msg
        );
    }
}

#[test]
fn a_load_that_is_not_a_word_of_the_window_is_refused() {
    for (name, at) in io::REFUSED_CODE {
        let c = io_check(name, &io::ann(name));
        assert!(!c.outcome.accepted(), "{name} was accepted");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule, r.offset),
            (Rule::Load, Some(*at)),
            "{name}: {}",
            r.msg
        );
        // an address known to be at or above the window's start says why it is not a word of the
        // window; one below it (io_below) or not known to be there (io_deref, the word read) does not
        assert_eq!(
            r.msg.contains("peripheral window"),
            !matches!(*name, "io_deref" | "io_below"),
            "{name}: {}",
            r.msg
        );
    }
}

#[test]
fn the_firmware_functions_that_read_the_window_are_checked() {
    for name in [
        "esp_hw_stack_guard_get_pc",
        "efuse_hal_get_minor_chip_version",
    ] {
        accepted(name);
    }
    let set = set_of(&named(&["get_act_lp_dbias", "efuse_hal_blk_version"]))
        .unwrap_or_else(|e| panic!("{e:?}"));
    for m in &set.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }
}

// ---- stores to the peripheral window (unit U14c) ----

#[test]
fn a_word_of_the_window_outside_the_deny_list_may_be_written() {
    for name in io::STORE_NAMES {
        let c = io_check(name, &io::ann(name));
        assert!(c.outcome.accepted(), "{name}: {:?}", c.outcome.rejects);
    }
}

#[test]
fn the_words_unit_u21a_opened_may_be_written() {
    for (name, from, to) in io::STORE_OPENED {
        let c = io_check(name, &mutate(&io::ann(name), from, to));
        assert!(
            c.outcome.accepted(),
            "{name}: {to}: {:?}",
            c.outcome.rejects
        );
    }
}

#[test]
fn the_clock_registers_of_the_modem_blocks_may_be_written() {
    for (name, from, to) in io::STORE_MODEM {
        let c = io_check(name, &mutate(&io::ann(name), from, to));
        assert!(
            c.outcome.accepted(),
            "{name}: {to}: {:?}",
            c.outcome.rejects
        );
    }
}

#[test]
fn a_store_whose_range_may_reach_a_denied_block_is_refused() {
    for (name, from, to, at) in io::STORE_REFUSED {
        let c = io_check(name, &mutate(&io::ann(name), from, to));
        assert!(!c.outcome.accepted(), "{name}: {to} was accepted");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule, r.offset),
            (Rule::Store, Some(*at)),
            "{name}: {to}: {}",
            r.msg
        );
        assert!(
            r.msg
                .contains("not a word of the peripheral window a store may write"),
            "{name}: {to}: {}",
            r.msg
        );
    }
}

#[test]
fn a_store_that_is_not_a_writable_word_of_the_window_is_refused() {
    for (name, at) in io::STORE_REFUSED_CODE {
        let c = io_check(name, &io::ann(name));
        assert!(!c.outcome.accepted(), "{name} was accepted");
        let r = &c.outcome.rejects[0];
        assert_eq!(
            (r.rule, r.offset),
            (Rule::Store, Some(*at)),
            "{name}: {}",
            r.msg
        );
        // an address at or above the window's start says why; a store to a block of the deny list
        // names the block
        assert_eq!(
            r.msg.contains("peripheral window"),
            *name != "ios_below",
            "{name}: {}",
            r.msg
        );
        // ios_straddle fails the window's end first, before the deny list
        let block = match *name {
            "ios_cache" => Some("CACHE [0x600c8000, 0x600c816c)"),
            "ios_first" => Some("MSPI0 [0x60002000, 0x60002344)"),
            "ios_last" => Some("MSPI1 [0x60003000, 0x60004000)"),
            _ => None,
        };
        if let Some(b) = block {
            assert!(
                r.msg
                    .contains(&format!("is not known to be apart from {b}")),
                "{name}: {}",
                r.msg
            );
        }
    }
}

#[test]
fn the_firmware_functions_that_write_the_window_are_checked() {
    accepted("spi_flash_encryption_hal_disable");
    let c = accepted("esp_reset_reason_set_hint");
    // the path to `jal __assert_func` (parcels 3 to 9) is dead under `p < 32768`
    assert_eq!(dead_points(&c), vec![3, 4, 5, 6, 7, 8, 9]);
    // p = 32768 is allowed: the call is made; `__assert_func` is a stop (U20b), so the path is live
    // and its frame is not in `stack 0`
    let wide = mutate(
        &ann("esp_reset_reason_set_hint"),
        "where  0 ≤ p ∧ p < 32768",
        "where  0 ≤ p ∧ p < 32769",
    );
    let (_, rs, msg) = rejected("esp_reset_reason_set_hint", &wide);
    assert_eq!(rs[0], (Rule::Sp, Some(0x6)), "{msg}");
    // unit U21a: CACHE + 0x16c (L1_CACHE_ACS_FAIL_INT_CLR) is a word a store may write
    let c = run(
        "esp_cache_err_clear_active_err",
        "#: fn esp_cache_err_clear_active_err []\n#:   stack  0\n",
    )
    .unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    // stores to FUNC_CTRL of HP_APM, LP_APM and CPU_APM, blocks of the deny list
    let (_, rs, msg) = rejected(
        "apm_hal_enable_ctrl_filter_all",
        "#: fn apm_hal_enable_ctrl_filter_all [e]\n#:   in     a0: int(e)\n#:   stack  0\n",
    );
    assert_eq!(
        rs,
        vec![
            (Rule::Store, Some(0x8)),
            (Rule::Store, Some(0x10)),
            (Rule::Store, Some(0x18))
        ],
        "{msg}"
    );
    assert!(
        msg.contains("is not known to be apart from HP_APM [0x60099000, 0x6009a000)"),
        "{msg}"
    );
}

// ---- the blocks of the window a function touches (unit U14d, a report) ----

#[test]
fn the_blocks_a_function_reads_and_writes_are_reported() {
    let blocks = |c: &Checked| {
        let asked = c.record.queries.get();
        let b = c.io_blocks();
        // the report asks entailments of its own, which `queries` does not count
        assert_eq!(c.record.queries.get(), asked);
        (b.reads, b.writes)
    };
    let none: Vec<&str> = vec![];
    // a constant address names its block (BUS_MONITOR is denied to stores only)
    let c = io_check("io_guard", &io::ann("io_guard"));
    assert_eq!(blocks(&c), (vec!["BUS_MONITOR"], none.clone()));
    let c = io_check("io_last", &io::ann("io_last"));
    // (0x600cfffc: since unit U21a the range of CACHE after L1_CACHE_ACS_FAIL_INT_CLR)
    assert_eq!(
        blocks(&c),
        (vec!["CACHE_L1_CACHE_ACS_FAIL_INT_RAW"], none.clone())
    );
    // a parameter anywhere in the window may be any block; one inside HP_SYSTEM only that one
    let c = io_check("io_param", &io::ann("io_param"));
    assert_eq!(
        blocks(&c).0.len(),
        nocompiler_typed::rv32::check::IO_BLOCKS.len()
    );
    let c = io_check("ios_param", &io::ann("ios_param"));
    assert_eq!(blocks(&c), (none.clone(), vec!["HP_SYSTEM"]));
    // the slot of ra in the frame is not the window
    let c = io_check("ios_frame", &io::ann("ios_frame"));
    assert_eq!(blocks(&c), (none.clone(), vec!["HP_SYSTEM"]));
    // firmware: several blocks, in address order; nothing at a dead point
    let c = accepted("rtc_clk_32k_disable_external");
    assert_eq!(
        blocks(&c),
        (
            vec!["IO_MUX", "PMU", "LP_AON"],
            vec!["IO_MUX", "PMU", "LP_AON"]
        )
    );
    let c = accepted("esp_reset_reason_set_hint");
    assert_eq!(blocks(&c), (none.clone(), vec!["LP_AON"]));
    let c = accepted("nc_sum");
    assert_eq!(blocks(&c), (none.clone(), none.clone()));
    // a rejected function reports nothing
    let c = io_check("io_straddle", &io::ann("io_straddle"));
    assert!(!c.outcome.accepted());
    assert_eq!(blocks(&c), (none.clone(), none));
}

// ---- the global variables a function touches (unit U15d, a report) ----

#[test]
fn the_globals_a_function_reads_and_writes_are_reported() {
    let globals = |c: &Checked| {
        let asked = c.record.queries.get();
        let g = c.globals();
        // the report asks entailments of its own, which `queries` does not count
        assert_eq!(c.record.queries.get(), asked);
        (g.reads, g.writes)
    };
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    // reads one global; reads and writes one; writes two, in the order of the `global` lines
    let c = accepted("xTaskGetTickCount");
    assert_eq!(globals(&c), (s(&["xTickCount"]), s(&[])));
    let c = accepted("vTaskSuspendAll");
    assert_eq!(
        globals(&c),
        (s(&["uxSchedulerSuspended"]), s(&["uxSchedulerSuspended"]))
    );
    let c = accepted("vPortYieldFromISR");
    assert_eq!(
        globals(&c),
        (s(&[]), s(&["port_xSchedulerRunning", "xPortSwitchFlag"]))
    );
    // addressed from gp (`in gp`, unit U15c), and through an index the facts bound
    let c = accepted("modem_clock_device_context");
    assert_eq!(globals(&c), (s(&["dev.1"]), s(&["dev.1"])));
    let c = accepted("instance");
    assert_eq!(globals(&c), (s(&["s_retention"]), s(&[])));
    // a flash object read at a constant address, a global written from gp; the stores into the
    // buffer `p` names (`sw a4, 8(a0)`, `sw a5, 12(a0)`) are no global
    let c = accepted("esp_flash_app_enable_os_functions");
    assert_eq!(
        globals(&c),
        (s(&["g_spi_lock_main_flash_dev"]), s(&["main_flash_arg"]))
    );
    // a global written as numbers is shown as its range
    let numeric = mutate(
        &ann("xTaskGetTickCount"),
        "global xTickCount ro",
        "borrow 1082167332 ↦ bytes[4] ro",
    );
    let c = run("xTaskGetTickCount", &numeric).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    assert_eq!(globals(&c), (s(&["[0x40809024, 0x40809028)"]), s(&[])));
    // a tail call is not an access: the callee's line has it
    let set = check_set(
        &elf(),
        &[
            ("spi_flash_op_lock", &ann("spi_flash_op_lock")),
            ("vTaskSuspendAll", &ann("vTaskSuspendAll")),
        ],
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    let m = |n: &str| set.members.iter().find(|m| m.record.name == n).unwrap();
    assert_eq!(globals(m("spi_flash_op_lock")), (s(&[]), s(&[])));
    assert_eq!(
        globals(m("vTaskSuspendAll")),
        (s(&["uxSchedulerSuspended"]), s(&["uxSchedulerSuspended"]))
    );
    // nothing for a function without globals, nor for a rejected one
    let c = accepted("nc_sum");
    assert_eq!(globals(&c), (s(&[]), s(&[])));
    let no_rw = mutate(
        &ann("vTaskSuspendAll"),
        "global uxSchedulerSuspended rw",
        "global uxSchedulerSuspended ro",
    );
    let c = run("vTaskSuspendAll", &no_rw).unwrap();
    assert!(!c.outcome.accepted());
    assert_eq!(globals(&c), (s(&[]), s(&[])));
}

// ---- unit U17a: the ROM image (`--rom`) ----

fn rom() -> nocompiler_typed::rv32::rom::Rom {
    let p = root().join("tests/rv32/fixtures/esp32c61_rev100_rom.elf");
    nocompiler_typed::rv32::rom::Rom::read(p.to_str().unwrap()).unwrap()
}

fn with_rom(
    elf: &[u8],
    fns: &[(&str, &str)],
    assumed: &[(&str, &str)],
) -> Result<SetChecked, SetError> {
    nocompiler_typed::rv32::check_set_rom(elf, Some(&rom()), fns, assumed)
}

#[test]
fn zero_length_contracts_do_not_cover_live_calls() {
    let image = elf();
    for (name, suffix, from, to, offset) in [
        (
            "tlsf_walk_pool_impl",
            "zero",
            "0: int(0)",
            "0: int(16)",
            0x50,
        ),
        (
            "rom:multi_heap_aligned_alloc_impl_offs",
            "zero.rom",
            "a1: int(0)",
            "a1: int(16)",
            0x1c,
        ),
        (
            "gpspi_flash_ll_get_buffer_data",
            "zero",
            "a2: int(0)",
            "a2: int(1)",
            0x10,
        ),
    ] {
        let text = ann(&format!("{}.{suffix}", name.trim_start_matches("rom:")));
        let memcpy = ann("memcpy.zero");
        let check = |contract: &str| {
            let mut inputs = vec![(name, contract)];
            if name == "gpspi_flash_ll_get_buffer_data" {
                inputs.push(("memcpy", &memcpy));
            }
            with_rom(&image, &inputs, &[])
        };
        assert!(
            check(&text)
                .unwrap()
                .members
                .iter()
                .all(|m| m.outcome.accepted())
        );
        let rejects = match check(&mutate(&text, from, to)) {
            Err((_, Failure::Record { rejects, .. })) => rejects,
            Ok(set) => set.members.into_iter().next().unwrap().outcome.rejects,
            Err(e) => panic!("{name}: {e:?}"),
        };
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == Rule::Call && r.offset == Some(offset)),
            "{name}"
        );
    }
}

/// `elf` with the 32-bit word at the address `addr` of its code replaced by `word`.
fn patched(elf: &[u8], addr: u32, word: u32) -> Vec<u8> {
    let e = nocompiler_rv::elf::Elf::parse(elf).unwrap();
    let a = u64::from(addr);
    let s = e
        .sections
        .iter()
        .find(|s| s.addr <= a && a + 4 <= s.addr + s.size && s.flags & 0x4 != 0)
        .unwrap();
    let off = (s.offset + a - s.addr) as usize;
    let mut out = elf.to_vec();
    out[off..off + 4].copy_from_slice(&word.to_le_bytes());
    out
}

#[test]
fn only_the_pinned_rom_image_is_read() {
    let p = root().join("tests/rv32/fixtures/esp32c61.elf");
    let e = nocompiler_typed::rv32::rom::Rom::read(p.to_str().unwrap())
        .err()
        .unwrap();
    assert!(
        e.contains("[rom] sha256 ") && e.contains(nocompiler_typed::rv32::rom::SHA256),
        "{e}"
    );
}

const ROM_USB_PRINT: [(&str, &str); 2] = [
    (
        "rom:usb_serial_device_print_is_enabled",
        "#: fn usb_serial_device_print_is_enabled [] out a0: int stack 16",
    ),
    (
        "rom:ets_efuse_usb_print_is_disabled",
        "#: fn ets_efuse_usb_print_is_disabled [] out a0: int stack 0\n\
         [at .Lets_efuse_usb_print_is_disabled_18]\n\
         #: join a0: int",
    ),
];

#[test]
fn a_rom_frame_is_checked_on_its_three_segments() {
    let rom = rom();
    let s = nocompiler_typed::rv32::check_set_rom(&elf(), Some(&rom), &ROM_USB_PRINT, &[])
        .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert_eq!(s.members.len(), 2);
    assert!(s.assumed.is_empty() && s.stubs.is_empty());
    assert_eq!(s.rom.as_deref(), Some(rom.path.as_str()));
    for m in &s.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }

    let caller = &s.members[0];
    assert_eq!(
        caller.record.dom(),
        [(0x4002_50d6, 16), (0x4003_4f22, 12), (0x4003_4f46, 12)]
    );
    // The two real callers return into the gap between the body and the helpers.
    let witness = nocompiler_typed::rv32::witness::find_in(&caller.record, &s.image).unwrap();
    assert_eq!(witness.ra, 0x4002_5474);
    for ra in [0x4002_5474, 0x4002_54f6] {
        assert!(!nocompiler_typed::rv32::check::dom_mem(
            &caller.record.full_dom(),
            ra
        ));
    }
    assert_eq!(caller.record.callees.len(), 1);
    assert_eq!(caller.record.callees[0].entry, 0x4001_f51a);
    let expected: Vec<_> = [
        "usb_serial_device_print_is_enabled",
        "ets_efuse_usb_print_is_disabled",
        "__riscv_save_0",
        "__riscv_restore_0",
    ]
    .into_iter()
    .map(|name| nocompiler_rv::rv32_elf::function(&rom.bytes, name).unwrap())
    .collect();
    assert_eq!(s.image.segs, expected);
    let pcs = |segments: &[usize]| {
        segments
            .iter()
            .flat_map(|i| expected[*i].instructions().into_iter().map(|(pc, _)| pc))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        caller
            .record
            .types
            .iter()
            .map(|(k, _)| caller.record.pc_of(*k))
            .collect::<Vec<_>>(),
        pcs(&[0, 2, 3])
    );
    assert_eq!(caller.record.tails.len(), 1);
    let tail: Vec<_> = caller.record.tails[0]
        .iter()
        .map(|k| caller.record.pc_of(*k))
        .collect();
    assert_eq!(tail, [&pcs(&[0])[1..], &pcs(&[3])[..]].concat());
}

#[test]
fn rom_channel_setter_needs_writable_global_and_saved_frame() {
    let switch = ann("uart_tx_switch");
    let setter = ann("ets_set_printf_channel");
    let check = |contract: &str| {
        with_rom(
            &elf(),
            &[
                ("rom:uart_tx_switch", contract),
                ("rom:ets_set_printf_channel", &setter),
            ],
            &[],
        )
        .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    let set = check(&switch);
    let f = &set.members[0].record;
    assert_eq!(f.entry, 0x4002_542c);
    assert_eq!(
        nocompiler_typed::rv32::witness::find_in(f, &set.image)
            .unwrap()
            .ra,
        0x4001_cf32
    );
    let bad = check(&mutate(&switch, "ets_printf_uart rw", "ets_printf_uart ro"));
    let rejects = &bad.members[0].outcome.rejects;
    assert!(
        rejects
            .iter()
            .any(|r| r.rule == Rule::Call && r.offset == Some(4)),
        "{rejects:?}"
    );
}

#[test]
fn a_uart_sender_cannot_forward_index_two_to_the_fifo_writer() {
    let tx = mutate(
        &ann("uart_serial_tx_one_char"),
        "0 <= n <= 1",
        "0 <= n <= 2",
    );
    let set = with_rom(
        &elf(),
        &[
            ("rom:uart_serial_tx_one_char", &tx),
            (
                "rom:uart_hal_get_txfifo_count",
                &ann("uart_hal_get_txfifo_count"),
            ),
            ("rom:uart_hal_write_fifo", &ann("uart_hal_write_fifo")),
        ],
        &[],
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    let rejects = &set.members[0].outcome.rejects;
    assert_eq!(rejects.len(), 1, "{rejects:?}");
    assert_eq!(
        (rejects[0].rule, rejects[0].offset),
        (Rule::Call, Some(0x1c))
    );
    assert!(rejects[0].msg.contains("uart_hal_write_fifo"));
}

#[test]
fn uart_receive_requires_a_writable_byte_and_live_return_addresses() {
    let rx = ann("uart_serial_rx_one_char");
    let wait = ann("uart_serial_rx_one_char_block");
    let count = ann("uart_hal_get_rxfifo_count");
    let fifo = ann("uart_hal_read_fifo");
    let check = |contract: &str| {
        with_rom(
            &elf(),
            &[
                ("rom:uart_serial_rx_one_char", contract),
                ("rom:uart_serial_rx_one_char_block", &wait),
                ("rom:uart_hal_get_rxfifo_count", &count),
                ("rom:uart_hal_read_fifo", &fifo),
            ],
            &[],
        )
        .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    let set = check(&rx);
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    for (entry, ra) in [(0x4002_53ac, 0x4002_559a), (0x4002_5394, 0x4002_5576)] {
        let f = &set
            .members
            .iter()
            .find(|m| m.record.entry == entry)
            .unwrap()
            .record;
        assert_eq!(
            nocompiler_typed::rv32::witness::find_in(f, &set.image)
                .unwrap()
                .ra,
            ra
        );
    }
    let bad = check(&mutate(&rx, "bytes[1] rw", "bytes[1] ro"));
    let rejects = &bad
        .members
        .iter()
        .find(|m| m.record.entry == 0x4002_53ac)
        .unwrap()
        .outcome
        .rejects;
    assert!(
        rejects
            .iter()
            .any(|r| r.rule == Rule::Store && r.offset == Some(0x14)),
        "{rejects:?}"
    );
}

#[test]
fn rom_receive_leaves_reject_read_only_outputs_and_out_of_window_ports() {
    let usb = "usb_serial_device_rx_one_char";
    for replacement in ["bytes[1] ro", "bytes[0] rw"] {
        let contract = mutate(&ann(usb), "bytes[1] rw", replacement);
        let bad = with_rom(
            &elf(),
            &[("rom:usb_serial_device_rx_one_char", &contract)],
            &[],
        )
        .unwrap();
        let rejects = &bad.members[0].outcome.rejects;
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == Rule::Store && r.offset == Some(0xc)),
            "{rejects:?}"
        );
    }
    for name in [
        "uart_hal_get_rxd_edge_cnt",
        "uart_hal_get_autobaud_sts",
        "uart_hal_get_high_pulse_cnt",
        "uart_hal_get_low_pulse_cnt",
        "uart_hal_get_intsts_mask",
    ] {
        let contract = mutate(&ann(name), "0 <= n <= 2 || n = 6", "n = 208");
        let bad = with_rom(&elf(), &[(&format!("rom:{name}"), &contract)], &[]).unwrap();
        let rejects = &bad.members[0].outcome.rejects;
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == Rule::Load && r.offset == Some(8)),
            "{name}: {rejects:?}"
        );
    }
}

#[test]
fn nested_flush_shares_only_complete_helpers() {
    use nocompiler_typed::rv32::{check::dom_mem, witness};
    let outer = ann("uart_tx_flush");
    let serial = ann("uart_serial_tx_flush");
    let usb = ann("usb_serial_device_tx_flush");
    let count = ann("uart_hal_get_txfifo_count");
    let check = |contract: &str| {
        with_rom(
            &elf(),
            &[
                ("rom:uart_tx_flush", contract),
                ("rom:usb_serial_device_tx_flush", &usb),
                ("rom:uart_serial_tx_flush", &serial),
                ("rom:uart_hal_get_txfifo_count", &count),
            ],
            &[],
        )
        .unwrap()
    };
    let set = check(&outer);
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    assert_eq!(set.image.segs.len(), 6);
    let root = set
        .members
        .iter()
        .find(|m| m.record.entry == 0x4002_5512)
        .unwrap();
    let f = &root.record;
    assert_eq!(witness::find_in(f, &set.image).unwrap().ra, 0x4001_d2b8);
    let site = 0x18 / 2;
    assert!(!f.dead(f.ty_at(site).unwrap()));
    let idx = f
        .callees
        .iter()
        .position(|c| c.entry == 0x4002_5368)
        .unwrap();
    assert!(!dom_mem(&f.callees[idx].dom, 0x4002_552e));
    assert!(dom_mem(&f.dom(), 0x4002_552e));
    for extra in [
        (0x4002_552e, 2),
        (0x4002_5512, 2),
        (0x4003_4f22, 10),
        (0x4003_4f48, 12),
    ] {
        let mut changed = f.clone();
        changed.callees[idx].dom.push(extra);
        assert_eq!(
            changed.instr(&root.code, site).unwrap_err().rule,
            Rule::Call
        );
    }
    for bad in [
        mutate(&outer, "stack 32", "stack 16"),
        mutate(&outer, "partial fn", "fn"),
    ] {
        let set = check(&bad);
        let rejects = &set
            .members
            .iter()
            .find(|m| m.record.entry == f.entry)
            .unwrap()
            .outcome
            .rejects;
        assert!(
            rejects
                .iter()
                .any(|r| r.rule == Rule::Call && r.offset == Some(0x18)),
            "{rejects:?}"
        );
    }
}

#[test]
fn uart_rom_frames_share_only_the_two_verified_segments() {
    let rom = rom();
    let tx = ann("uart_serial_tx_one_char");
    let flush = ann("uart_serial_tx_flush");
    let count = ann("uart_hal_get_txfifo_count");
    let write = ann("uart_hal_write_fifo");
    let fns = [
        ("rom:uart_serial_tx_one_char", tx.as_str()),
        ("rom:uart_serial_tx_flush", flush.as_str()),
        ("rom:uart_hal_get_txfifo_count", count.as_str()),
        ("rom:uart_hal_write_fifo", write.as_str()),
    ];
    let check = |r| nocompiler_typed::rv32::check_set_rom(&elf(), Some(r), &fns, &[]);
    let set = check(&rom).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    assert_eq!(set.image.segs.len(), 6);
    for (name, size, ra) in [(fns[0].0, 40, 0x4002_54a6), (fns[1].0, 18, 0x4002_552e)] {
        let f = &set
            .members
            .iter()
            .find(|m| m.record.name == name)
            .unwrap()
            .record;
        assert_eq!(
            f.dom(),
            [(f.entry, size), (0x4003_4f22, 12), (0x4003_4f46, 12)]
        );
        assert_eq!(
            nocompiler_typed::rv32::witness::find_in(f, &set.image)
                .unwrap()
                .ra,
            ra
        );
        if size == 40 {
            assert!(!nocompiler_typed::rv32::check::dom_mem(
                &f.full_dom(),
                0x4002_54e8
            ));
        }
    }
    // Mutate only the second body. The first body's matching helpers cannot
    // stand in for verification of the second body's instruction stream.
    let bad = nocompiler_typed::rv32::rom::Rom {
        path: rom.path.clone(),
        bytes: patched(&rom.bytes, 0x4002_536c, 0x8522_0001),
    };
    assert!(matches!(check(&bad), Err((name, Failure::Elf(_))) if name == fns[1].0));
}

#[test]
fn a_rom_frame_refuses_changes_to_any_segment() {
    let rom = rom();
    for (part, addr, changed) in [
        ("caller", 0x4002_50de, 0x0005_3513),
        ("__riscv_save_0", 0x4003_4f22, 0xc04a_1101),
        ("__riscv_restore_0", 0x4003_4f46, 0x4492_4906),
    ] {
        let bad = nocompiler_typed::rv32::rom::Rom {
            path: rom.path.clone(),
            bytes: patched(&rom.bytes, addr, changed),
        };
        let Err((name, Failure::Elf(msg))) =
            nocompiler_typed::rv32::check_set_rom(&elf(), Some(&bad), &ROM_USB_PRINT, &[])
        else {
            panic!("expected to refuse the modified {part}");
        };
        assert_eq!(name, ROM_USB_PRINT[0].0);
        assert!(msg.contains(part), "{msg}");
    }
}

#[test]
fn a_rom_frame_needs_its_rom_image_and_stack_contract() {
    let rom = rom();
    let bare = ROM_USB_PRINT.map(|(n, a)| (n.strip_prefix("rom:").unwrap(), a));
    let Err((_, Failure::Record { rejects, .. })) =
        nocompiler_typed::rv32::check_set(&rom.bytes, &bare)
    else {
        panic!("expected to refuse this frame outside the ROM input");
    };
    assert_eq!(
        (rejects[0].rule, rejects[0].offset),
        (Rule::Profile, Some(0))
    );

    let mut fns = ROM_USB_PRINT;
    let too_small = fns[0].1.replace("stack 16", "stack 0");
    fns[0].1 = &too_small;
    let s = with_rom(&elf(), &fns, &[]).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert!(!s.members[0].outcome.accepted());
    assert!(
        s.members[0]
            .outcome
            .rejects
            .iter()
            .any(|r| { r.rule == Rule::Sp && r.offset == Some(0x4003_4f22 - 0x4002_50d6) })
    );
}

#[test]
fn a_rom_function_joins_the_set_through_its_jump_table_entry() {
    let (caller, imp) = (
        ann("cache_hal_get_cache_line_size"),
        ann("Cache_Get_Line_Size"),
    );
    let fns = [
        ("cache_hal_get_cache_line_size", caller.as_str()),
        ("Cache_Get_Line_Size", imp.as_str()),
    ];
    let s = with_rom(&elf(), &fns, &[]).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert_eq!(s.stubs, ["__call_Cache_Get_Line_Size"]);
    assert!(s.rom.is_some());
    let names: Vec<&str> = s.members.iter().map(|m| m.record.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "cache_hal_get_cache_line_size",
            "__call_Cache_Get_Line_Size",
            "Cache_Get_Line_Size"
        ]
    );
    for m in &s.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }
    // the entry: 4 bytes at 0x40000614, the implementation's signature, a tail call to it
    let stub = &s.members[1].record;
    assert_eq!((stub.entry, stub.size), (0x4000_0614, 2));
    assert_eq!(
        format!("{:?}", stub.sig),
        format!("{:?}", s.members[2].record.sig)
    );
    assert_eq!(stub.callees.len(), 1);
    assert_eq!(
        (stub.callees[0].name.as_str(), stub.callees[0].entry),
        ("Cache_Get_Line_Size", 0x4002_ae14)
    );
    // segments from both images, apart
    let bases: Vec<u32> = s.image.segs.iter().map(|c| c.base).collect();
    assert_eq!(bases, [0x4080_51dc, 0x4000_0614, 0x4002_ae14]);
    assert_eq!(s.image.overlap(), None);
    // without the ROM image the implementation has no bytes: the firmware's symbol of that name is
    // an absolute one at the jump-table entry
    let e = check_set(&elf(), &fns).err().unwrap();
    assert!(
        matches!(&e, (n, Failure::Elf(m)) if n == "Cache_Get_Line_Size" && m.contains("--rom esp32c61_rev100_rom.elf")),
        "{e:?}"
    );
    // a set with nothing from the ROM does not rest on it
    let leaf = ann("esp_reset_reason_get_hint");
    let s = with_rom(&elf(), &[("esp_reset_reason_get_hint", leaf.as_str())], &[]).unwrap();
    assert!(s.rom.is_none() && s.stubs.is_empty());
}

#[test]
fn a_rom_implementation_may_be_assumed_behind_its_entry() {
    let (caller, imp) = (
        ann("cache_hal_get_cache_line_size"),
        ann("Cache_Get_Line_Size"),
    );
    let s = with_rom(
        &elf(),
        &[("cache_hal_get_cache_line_size", caller.as_str())],
        &[("Cache_Get_Line_Size", imp.as_str())],
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert_eq!(s.stubs, ["__call_Cache_Get_Line_Size"]);
    assert_eq!(s.members.len(), 2);
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    assert_eq!(s.assumed.len(), 1);
    assert_eq!(s.assumed[0].code.base, 0x4002_ae14);
}

#[test]
fn rom_calls_that_cannot_join_the_set_are_refused() {
    let caller = ann("cache_hal_get_cache_line_size");
    let msg = |s: &SetChecked| {
        let m = s
            .members
            .iter()
            .find(|m| m.record.name == "cache_hal_get_cache_line_size")
            .unwrap();
        assert!(!m.outcome.accepted());
        let r = &m.outcome.rejects[0];
        assert_eq!((r.rule, r.offset), (Rule::Call, Some(0x16)));
        r.msg.clone()
    };
    // the implementation is not in the set: the message names it
    let s = with_rom(
        &elf(),
        &[("cache_hal_get_cache_line_size", caller.as_str())],
        &[],
    )
    .unwrap();
    assert!(s.stubs.is_empty());
    let m = msg(&s);
    assert!(
        m.contains("`__call_Cache_Get_Line_Size` (0x40000614), the ROM's jump-table entry of `Cache_Get_Line_Size` (0x4002ae14): add `--function Cache_Get_Line_Size --ann FILE.ann`"),
        "{m}"
    );
    // the tail call redirected to `__call_software_reset` (0x40000094): `jalr zero, -346(t1)`
    let reset = patched(&elf(), 0x4080_51f2, 0xea63_0067);
    let imp = ann("Cache_Get_Line_Size");
    let s = with_rom(
        &reset,
        &[
            ("cache_hal_get_cache_line_size", caller.as_str()),
            ("Cache_Get_Line_Size", imp.as_str()),
        ],
        &[],
    )
    .unwrap();
    assert!(s.stubs.is_empty());
    let m = msg(&s);
    assert!(
        m.contains("`__call_software_reset` (0x40000094), the ROM's jump-table entry of `software_reset`, which resets the chip"),
        "{m}"
    );
    // the tail call redirected to 0x4000080c, the `c.unimp` parcels of the table: `jalr zero,
    // 1566(t1)`, neither a jump-table entry nor a ROM function
    let unimp = patched(&elf(), 0x4080_51f2, 0x61e3_0067);
    let s = with_rom(
        &unimp,
        &[("cache_hal_get_cache_line_size", caller.as_str())],
        &[],
    )
    .unwrap();
    assert!(s.stubs.is_empty());
    let m = msg(&s);
    assert!(
        m.contains(
            "the call goes to 0x4000080c, in the ROM region, which is neither a jump-table entry"
        ) && m.contains("nor the entry of a function of the ROM image"),
        "{m}"
    );
    // the four addresses of the reset functions and their entries
    assert_eq!(rom().noreturn().len(), 4);
    // without the ROM image: give it
    let s = check_set(
        &elf(),
        &[("cache_hal_get_cache_line_size", caller.as_str())],
    )
    .unwrap();
    let m = msg(&s);
    assert!(
        m.contains("in the ROM region") && m.contains("`--rom esp32c61_rev100_rom.elf`"),
        "{m}"
    );
    // the functions that reset the chip cannot be named, proved or assumed
    let any = "#: fn F []\n#:   stack 0\n";
    for n in ["software_reset", "software_reset_cpu"] {
        let a = any.replace('F', n);
        let e = with_rom(&elf(), &[(n, a.as_str())], &[]).err().unwrap();
        assert!(
            matches!(&e, (_, Failure::Set(m)) if m.contains(&format!("`{n}` resets the chip"))),
            "{e:?}"
        );
        let e = with_rom(
            &elf(),
            &[("cache_hal_get_cache_line_size", caller.as_str())],
            &[(n, a.as_str())],
        )
        .err()
        .unwrap();
        assert!(matches!(&e, (_, Failure::Set(_))), "{e:?}");
    }
}

// ---- unit U17b: the ROM's objects in `global` lines ----

/// The `.ann` texts of `names`, from the fixtures.
fn anns(names: &[&str]) -> Vec<(String, String)> {
    names.iter().map(|n| (n.to_string(), ann(n))).collect()
}

fn pairs(v: &[(String, String)]) -> Vec<(&str, &str)> {
    v.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect()
}

/// The `[annotation]` message a set is refused with.
fn ann_error(r: Result<SetChecked, SetError>) -> String {
    match r {
        Err((_, Failure::Ann(e))) => e.msg,
        Err((n, e)) => panic!("{n}: not an annotation error: {e:?}"),
        Ok(_) => panic!("accepted"),
    }
}

#[test]
fn firmware_and_rom_functions_name_the_roms_objects() {
    let v = anns(&[
        "esp_clk_cpu_freq",
        "esp_rom_get_bootloader_offset",
        "multi_heap_in_rom_init",
        "__esp_sys_init_fn_init_bootloader_offset",
        "ets_get_cpu_frequency",
        "ets_update_cpu_frequency",
        "ets_get_bootloader_offset",
        "multi_heap_os_funcs_init",
    ]);
    let s = with_rom(&elf(), &pairs(&v), &[]).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    for m in &s.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }
    let globals = |name: &str| {
        s.members
            .iter()
            .find(|m| m.record.name == name)
            .unwrap()
            .global_names
            .clone()
    };
    let g = |n: &str, a: u32| (n.to_string(), a, 4);
    // a `.data_*` section (SHF_WRITE, not SHF_ALLOC), at or above dram0_rtos_reserved_start
    assert_eq!(
        globals("esp_clk_cpu_freq"),
        [g("s_ticks_per_us", 0x4084_fb8c)]
    );
    assert_eq!(
        globals("ets_update_cpu_frequency"),
        [g("s_ticks_per_us", 0x4084_fb8c)]
    );
    assert_eq!(
        globals("multi_heap_in_rom_init"),
        [g("s_multi_heap_os_funcs", 0x4084_fb44)]
    );
    // below it, `ro`, next to a firmware object
    assert_eq!(
        globals("esp_rom_get_bootloader_offset"),
        [
            g("offset_of_active_bootloader.0", 0x4080_7318),
            g("g_offset_of_active_bootloader", 0x4084_e67c)
        ]
    );
    assert_eq!(
        s.stubs,
        [
            "__call_ets_get_cpu_frequency",
            "__call_ets_get_bootloader_offset",
            "__call_multi_heap_os_funcs_init"
        ]
    );
}

#[test]
fn a_name_means_the_object_of_the_functions_image() {
    // both images have an `s_intr_handlers`: a firmware function's is the firmware's
    let get = ann("intr_handler_get");
    let s = with_rom(&elf(), &[("intr_handler_get", get.as_str())], &[]).unwrap();
    assert_eq!(s.members[0].global_names[0].1, 0x4080_8d28);
    assert!(s.members[0].outcome.accepted());
    // a ROM function's is the ROM image's, below dram0_rtos_reserved_start
    let imp = ann("Cache_Get_Line_Size");
    let ro = mutate(
        &imp,
        "#:   stack  0",
        "#:   global s_intr_handlers ro\n#:   stack  0",
    );
    let s = with_rom(&elf(), &[("Cache_Get_Line_Size", ro.as_str())], &[]).unwrap();
    assert_eq!(
        s.members[0].global_names,
        [("s_intr_handlers".to_string(), 0x4084_f4c8, 256)]
    );
    let rw = mutate(
        &imp,
        "#:   stack  0",
        "#:   global s_intr_handlers rw\n#:   stack  0",
    );
    let e = ann_error(with_rom(
        &elf(),
        &[("Cache_Get_Line_Size", rw.as_str())],
        &[],
    ));
    assert!(e.contains("gives to the heap after start-up"), "{e}");
}

#[test]
fn rom_objects_a_global_line_may_not_name() {
    let imp = ann("ets_get_cpu_frequency");
    let with = |line: &str| {
        let t = mutate(
            &imp,
            "#:   stack  0",
            &format!("#:   {line}\n#:   stack  0"),
        );
        ann_error(with_rom(
            &elf(),
            &[("ets_get_cpu_frequency", t.as_str())],
            &[],
        ))
    };
    // `rw` on the heap side, on the mask ROM's `.rodata` and on its `.rodata.interface` (SHF_WRITE)
    let e = with("global g_offset_of_active_bootloader rw");
    assert!(
        e.contains("[0x4084e67c, 0x4084e680) is ROM data below 0x4084f5c8"),
        "{e}"
    );
    let e = with("global __clz_tab rw");
    assert!(e.contains("__clz_tab is in the mask ROM (.rodata)"), "{e}");
    let e = with("global crc16_le_table_ptr rw");
    assert!(e.contains("in the mask ROM (.rodata.interface)"), "{e}");
    // `ro` is allowed there
    for line in [
        "global __clz_tab ro",
        "global g_offset_of_active_bootloader ro",
    ] {
        let t = mutate(
            &imp,
            "#:   stack  0",
            &format!("#:   {line}\n#:   stack  0"),
        );
        with_rom(&elf(), &[("ets_get_cpu_frequency", t.as_str())], &[])
            .unwrap_or_else(|(n, e)| panic!("{line}: {n}: {e:?}"));
    }
    // an object outside the two ranges, a symbol with no size, a missing one
    let e = with("global g_shared_buffers ro");
    assert!(
        e.contains("(.bss_shared_bufs) is neither in the ROM's data"),
        "{e}"
    );
    let e = with("global _bss_start_ets ro");
    assert!(e.contains("not a data object"), "{e}");
    let e = with("global no_such_object ro");
    assert!(e.contains("no symbol named no_such_object"), "{e}");
    // a firmware function: the firmware has no such object either
    let caller = mutate(
        &ann("esp_clk_cpu_freq"),
        "global s_ticks_per_us ro",
        "global no_such_object ro",
    );
    let e = ann_error(with_rom(
        &elf(),
        &[("esp_clk_cpu_freq", caller.as_str())],
        &[],
    ));
    assert!(
        e.contains("no symbol named no_such_object in the image; in the ROM image"),
        "{e}"
    );
    // without the ROM image, the firmware has no `s_ticks_per_us`
    let fw = ann("esp_clk_cpu_freq");
    let e = ann_error(check_set(&elf(), &[("esp_clk_cpu_freq", fw.as_str())]));
    assert!(e.contains("no symbol named s_ticks_per_us"), "{e}");
}

#[test]
fn the_screen_holds_an_assumed_rom_function_to_its_rom_globals() {
    let caller = ann("esp_clk_cpu_freq");
    let imp = ann("ets_get_cpu_frequency");
    let s = with_rom(
        &elf(),
        &[("esp_clk_cpu_freq", caller.as_str())],
        &[("ets_get_cpu_frequency", imp.as_str())],
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    // without the `global` line its load of s_ticks_per_us is in no range of the contract
    let bare = mutate(&imp, "#:   global s_ticks_per_us ro\n", "");
    match with_rom(
        &elf(),
        &[("esp_clk_cpu_freq", caller.as_str())],
        &[("ets_get_cpu_frequency", bare.as_str())],
    ) {
        Err((_, Failure::Assume { msg, .. })) => {
            assert!(msg.contains("reads 0x4084fb8c"), "{msg}");
            assert!(
                msg.contains("in no global variable of the signature"),
                "{msg}"
            );
        }
        Err((n, e)) => panic!("{n}: {e:?}"),
        Ok(_) => panic!("accepted"),
    }
}

// ---- unit U17c: libgcc's 64-bit division in the ROM ----

#[test]
fn single_digit_join_preserves_the_radix_but_not_an_unproved_loop_exit() {
    let caller = ann("__ultoa_invert.digit");
    let div = ann("__udivdi3.rom");
    let rem = ann("__umoddi3.rom");
    let check = |text: &str| {
        with_rom(
            &elf(),
            &[
                ("__ultoa_invert", text),
                ("rom:__udivdi3", &div),
                ("rom:__umoddi3", &rem),
            ],
            &[],
        )
        .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"))
    };
    assert!(check(&caller).members.iter().all(|m| m.outcome.accepted()));
    let two_digits = mutate(&caller, "n < 10", "n ≤ 10");
    assert!(
        check(&two_digits).members.iter().any(|m| m
            .outcome
            .rejects
            .iter()
            .any(|r| r.offset == Some(0x70)))
    );
}

#[test]
fn rom_division_checks_all_shift_windows_without_assumptions() {
    let caller = ann("rtc_time_us_to_slowclk");
    let div = ann("__udivdi3.rom");
    let rem = ann("__umoddi3.rom");
    let set = with_rom(
        &elf(),
        &[
            ("rtc_time_us_to_slowclk", &caller),
            ("rom:__udivdi3", &div),
            ("rom:__umoddi3", &rem),
        ],
        &[],
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert!(set.assumed.is_empty());
    assert_eq!(set.members.len(), 5);
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    for (name, contract) in [("rom:__udivdi3", div), ("rom:__umoddi3", rem)] {
        for (old, new) in [
            ("d < 256)", "d < 257)"),
            ("d < 65536)", "d < 65537)"),
            ("d < 16777216)", "d < 16777217)"),
            ("k = 24", "k = 23"),
            ("#:   global __clz_tab ro", ""),
        ] {
            let bad = mutate(&contract, old, new);
            let set = with_rom(&elf(), &[(name, &bad)], &[])
                .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
            let errors = &set.members[0].outcome.rejects;
            assert!(
                errors
                    .iter()
                    .any(|r| r.offset == Some(0x2e) && matches!(r.rule, Rule::Load)),
                "{name} {old}: {errors:?}"
            );
        }
    }
}

#[test]
fn the_roms_division_is_assumed_for_its_caller() {
    let caller = ann("rtc_time_us_to_slowclk");
    let (div, rem) = (ann("__udivdi3"), ann("__umoddi3"));
    let assumed = [("__udivdi3", div.as_str()), ("__umoddi3", rem.as_str())];
    let s = with_rom(
        &elf(),
        &[("rtc_time_us_to_slowclk", caller.as_str())],
        &assumed,
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert_eq!(s.stubs, ["__call___udivdi3", "__call___umoddi3"]);
    assert!(s.rom.is_some());
    assert!(
        s.members.iter().all(|m| m.outcome.accepted()),
        "{:?}",
        s.members
            .iter()
            .map(|m| &m.outcome.rejects)
            .collect::<Vec<_>>()
    );
    let bases: Vec<u32> = s.assumed.iter().map(|a| a.code.base).collect();
    assert_eq!(bases, [0x4003_1036, 0x4003_1394]);
    // the callees read __clz_tab, a ROM object: the caller lends it (unit U15b)
    let bare = mutate(&caller, "#:   global __clz_tab ro\n", "");
    let s = with_rom(
        &elf(),
        &[("rtc_time_us_to_slowclk", bare.as_str())],
        &assumed,
    )
    .unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    let r = format!("{:?}", s.members[0].outcome.rejects);
    assert!(!s.members[0].outcome.accepted());
    assert!(
        r.contains("borrows bytes [0x4003b140, 0x4003b240) ro"),
        "{r}"
    );
}

// ---- word fields of borrowed ranges (unit U18b) ----

const PMU: &str = "pmu_hal_hp_set_sleep_active_backup_enable";

/// The HAL functions of U18b: the first `lw` reads a field of the context, which gives the
/// peripheral block's base, and the accesses through it are words of the window. The witness
/// writes the field's word.
#[test]
fn word_fields_give_the_loaded_word() {
    let names = [
        "pmu_hal_hp_set_sleep_active_backup_enable",
        "pmu_hal_hp_set_sleep_active_backup_disable",
        "pmu_hal_hp_set_sleep_modem_backup_enable",
        "pmu_hal_hp_set_sleep_modem_backup_disable",
        "pmu_hal_hp_set_modem_active_backup_enable",
        "pmu_hal_hp_set_modem_active_backup_disable",
        "spi_flash_hal_check_status",
        "spi_flash_hal_gpspi_check_status",
    ];
    for name in names {
        let c = accepted(name);
        let w = nocompiler_typed::rv32::witness::find(&c.record, &c.code)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(w.words.len(), 1, "{name}");
    }
    // the type after `lw a5, 0(a0)` (parcel 1): a5 is the PMU's base, a number
    let c = accepted(PMU);
    let (_, t) = &c.record.types[1];
    let a5 = t.reg(15).unwrap();
    assert!(a5.is_const() && a5.konst == 0x600b_0000, "{a5:?}");
    let w = nocompiler_typed::rv32::witness::find(&c.record, &c.code).unwrap();
    let p = w.vals.iter().find(|(x, _)| *x == 0).unwrap().1 as u32;
    assert_eq!(w.words, [(p, 0x600b_0000)]);
}

#[test]
fn word_fields_refused() {
    let pmu = ann(PMU);
    // no field: the address read is an unknown word
    let (first, rs, _) = rejected(PMU, &mutate(&pmu, " {0: int(0x600B0000)}", ""));
    assert_eq!(first, First::Instr(5));
    assert_eq!(rs[0], (Rule::Load, Some(0xa)));
    // a field that points into LP_WDT, a block no store may write
    let (first, rs, msg) = rejected(
        PMU,
        &mutate(&pmu, "ro {0: int(0x600B0000)}", "ro {0: int(0x600B1C00)}"),
    );
    assert_eq!((first, rs[0]), (First::Instr(7), (Rule::Store, Some(0xe))));
    assert!(msg.contains("LP_WDT"), "{msg}");
    // a store into the bytes of a field
    let item = mutate(
        &ann("vListInitialiseItem"),
        "bytes[20] rw",
        "bytes[20] rw {16: int(0)}",
    );
    let (first, rs, msg) = rejected("vListInitialiseItem", &item);
    assert_eq!((first, rs), (First::Instr(0), vec![(Rule::Store, Some(0))]));
    assert!(msg.contains("not known to miss the word field"), "{msg}");
    // a field whose bytes may be a global's (`fieldsOk`)
    let glob = mutate(
        &pmu,
        "#:   stack  0",
        "#:   global xTickCount ro\n#:   stack  0",
    );
    let (first, rs, msg) = rejected(PMU, &glob);
    assert_eq!((first, rs), (First::FieldsOk, vec![(Rule::Sig, None)]));
    assert!(
        msg.contains("not known to miss the global variable"),
        "{msg}"
    );
    // ... and accepted when the entry constraint keeps it apart
    let apart = mutate(&glob, "4 ∣ p", "4 ∣ p ∧ 1082167336 ≤ p");
    assert!(run(PMU, &apart).unwrap().outcome.accepted());
    // a field on a global (a constant range)
    let on_glob = mutate(
        &pmu,
        "#:   stack  0",
        "#:   borrow 1082167332 ↦ bytes[4] ro {0: int(0)}\n#:   stack  0",
    );
    let (first, _, msg) = rejected(PMU, &on_glob);
    assert_eq!(first, First::StructOk);
    assert!(msg.contains("constant range"), "{msg}");
    // (unit U22b) a function with fields may call a callee it lends nothing (U18b refused it)
    let caller = mutate(
        &ann("realtime_getres"),
        "bytes[12] rw",
        "bytes[16] rw {12: int(0)}",
    );
    let s = set_of(&[("realtime_getres", caller), (CALLEE, ann(CALLEE))]).unwrap();
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
}

/// The width and position of a word field on riscv32: 4 bytes, 4-aligned, inside the range.
#[test]
fn word_fields_are_4_aligned_bytes() {
    let spi = ann("spi_flash_hal_check_status");
    let field = "ro {4: int(0x60003000)}";
    // two fields 4 bytes apart (8 bytes apart on RV64)
    let two = mutate(&spi, field, "ro {0: int(7), 4: int(0x60003000)}");
    assert!(
        run("spi_flash_hal_check_status", &two)
            .unwrap()
            .outcome
            .accepted()
    );
    // two fields that overlap: the annotation is refused
    let overlap = mutate(&spi, field, "ro {2: int(7), 4: int(0x60003000)}");
    let (rule, _, msg) = record_error("spi_flash_hal_check_status", &overlap);
    assert_eq!(rule, Rule::Annotation);
    assert!(msg.contains("fields 2 and 4 overlap"), "{msg}");
    // a field that is not 4-aligned when the range is: the facts contradict each other, and there
    // is no witness (so no `proved`)
    for to in ["ro {2: int(0x60003000)}", "ro {8: int(0x60003000)}"] {
        let bad = mutate(&spi, field, to);
        let c = run("spi_flash_hal_check_status", &bad).unwrap();
        let e = nocompiler_typed::rv32::witness::find(&c.record, &c.code).unwrap_err();
        assert!(e.contains("contradict each other"), "{to}: {e}");
    }
}

// ---- stops (unit U20b): calls to `abort` and `__assert_func` that may be made ----

const ASSERT: (u32, &str) = (0x4080_4036, "__assert_func");
const ABORT: (u32, &str) = (0x4080_3fc0, "abort");

fn stops_of(c: &Checked) -> Vec<(u32, &str)> {
    c.record
        .stops
        .iter()
        .map(|(a, n)| (*a, n.as_str()))
        .collect()
}

/// The image's stops, by address: one function symbol each.
#[test]
fn the_image_has_two_stops() {
    let t = nocompiler_typed::rv32::stop_table(&elf()).unwrap();
    assert_eq!(
        t,
        vec![
            (ABORT.0, ABORT.1.to_string()),
            (ASSERT.0, ASSERT.1.to_string())
        ]
    );
}

/// A call to a stop at a live point ends the path; the record lists the stop, and the instruction
/// after it is reached by no edge (pcTaskGetName's `auipc ra` + `jalr ra`, mmu_hal_pages_to_bytes's
/// `jal ra` to `abort`, xTaskGetIdleTaskHandleForCore's backward branch into the stop's block).
#[test]
fn live_calls_to_a_stop_end_their_paths() {
    for (name, stop) in [
        ("rtc_clk_xtal_freq_get", ASSERT),
        ("mmu_hal_pages_to_bytes", ABORT),
        ("pcTaskGetName", ASSERT),
        ("xTaskGetIdleTaskHandleForCore", ASSERT),
    ] {
        let c = accepted(name);
        assert_eq!(stops_of(&c), vec![stop], "{name}");
    }
    // the function's own `jal ra` goes to `__assert_func`; the `ret` after the `beq` is live
    let c = accepted("rtc_clk_xtal_freq_get");
    assert!(dead_points(&c).is_empty());
    // a function without a live call to a stop has none
    assert!(accepted("nc_sum").record.stops.is_empty());
}

/// A set: the caller with a stop, its tail callee without one.
#[test]
fn a_set_lists_the_stops_of_each_function() {
    let s = set_of(&named(&[
        "vPortExitCritical",
        "vPortClearInterruptMaskFromISR",
    ]))
    .unwrap();
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    let st: Vec<Vec<u32>> = s.members.iter().map(|m| m.record.stop_addrs()).collect();
    assert_eq!(st, vec![vec![ASSERT.0], vec![]]);
}

/// A function every path of which ends at a stop never returns: accepted with `ensures false`
/// only (design question 7 (a)). Rust refuses it; the Lean checker accepts the record.
#[test]
fn an_always_stopping_function_needs_ensures_false() {
    let c = accepted("prvDeleteTCB.part.0");
    assert_eq!(stops_of(&c), vec![ASSERT]);
    let bare = mutate(&ann("prvDeleteTCB.part.0"), "#:   ensures false\n", "");
    let c = run("prvDeleteTCB.part.0", &bare).unwrap();
    assert_eq!(
        c.outcome.first,
        Some(First::NoReturn),
        "{:?}",
        c.outcome.rejects
    );
    assert_eq!(c.outcome.rejects[0].rule, Rule::Ret);
    assert!(
        c.outcome.rejects[0]
            .msg
            .contains("ends at a stop (`__assert_func` (0x40804036))")
            && c.outcome.rejects[0].msg.contains("`ensures false`"),
        "{}",
        c.outcome.rejects[0].msg
    );
    let text =
        nocompiler_typed::rv32::lean::module(&c.record, &c.code, &c.outcome, None, "RV32Prove.fn");
    assert!(text.contains("theorem chk : fn.check code = true := by decide +kernel"));
    assert!(!text.contains("theorem meets"));
}

/// A stop is neither proved nor assumed.
#[test]
fn a_stop_is_not_a_member_of_a_set() {
    let a = "#: fn abort []\n#:   ensures false\n#:   stack  0\n";
    match run("abort", a) {
        Err(Failure::Set(m)) => assert!(m.contains("`abort` (0x40803fc0) is a stop"), "{m}"),
        r => panic!("{:?}", r.map(|c| c.outcome.rejects)),
    }
    let r = nocompiler_typed::rv32::check_set_assuming(
        &elf(),
        &[("check_lock_nonzero", ann("check_lock_nonzero").as_str())],
        &[("__assert_func", a)],
    );
    match r {
        Err((_, Failure::Set(m))) => {
            assert!(m.contains("`__assert_func` (0x40804036) is a stop"), "{m}")
        }
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("a stop was assumed"),
    }
}

/// (Unit U20c) A callee that may stop: the caller's record holds the callee's stops with its own
/// (`Prog.okAS`), and a record whose stops miss a callee's is refused at the call.
#[test]
fn a_caller_holds_the_stops_of_its_callees() {
    use nocompiler_typed::rv32::{ann as ann_, check::Callee, infer};
    let elf = elf();
    let code = nocompiler_rv::rv32_elf::function(&elf, "flash_init_state").unwrap();
    let callees: Vec<Callee> = ["spi_flash_init_chip_state", "mspi_timing_flash_tuning"]
        .iter()
        .map(|n| {
            let c = nocompiler_rv::rv32_elf::function(&elf, n).unwrap();
            let a = ann_::parse(&ann(n), n).unwrap();
            Callee {
                name: n.to_string(),
                entry: c.base,
                sig: infer::signature(n, &a).unwrap(),
                dom: vec![(c.base, 2 * c.halves.len() as u64)],
                stops: if *n == "spi_flash_init_chip_state" {
                    vec![(ASSERT.0, ASSERT.1.to_string())]
                } else {
                    vec![(ABORT.0, ABORT.1.to_string())]
                },
                keeps: None,
            }
        })
        .collect();
    let a = ann_::parse(&ann("flash_init_state"), "flash_init_state").unwrap();
    let f = infer::build_in(&code, "flash_init_state", &a, callees, Default::default()).unwrap();
    // the call's callee may reach `__assert_func`, the tail callee `abort`: the caller both
    assert_eq!(
        f.stops,
        vec![
            (ABORT.0, ABORT.1.to_string()),
            (ASSERT.0, ASSERT.1.to_string())
        ]
    );
    assert!(f.check(&code).accepted());
    // without the callee's stop in the caller's list, the call is refused
    let short = nocompiler_typed::rv32::check::Fn {
        stops: vec![(ABORT.0, ABORT.1.to_string())],
        ..f
    };
    let r = short.check(&code).rejects;
    assert_eq!(r[0].rule, Rule::Call, "{r:?}");
    assert!(
        r[0].msg.contains(
            "the callee `spi_flash_init_chip_state` may stop at `__assert_func` (0x40804036)"
        ),
        "{}",
        r[0].msg
    );
}

/// (Unit U20c) Closed sets whose callees may stop: each caller lists the stops of the callees it
/// calls or tail-calls, through every level.
#[test]
fn callers_inherit_the_stops_of_a_closed_set() {
    for (names, want) in [
        (
            &[
                "periph_rcc_exit",
                "vPortExitCritical",
                "vPortClearInterruptMaskFromISR",
            ][..],
            vec![vec![ASSERT.0], vec![ASSERT.0], vec![]],
        ),
        (
            &["esp_clk_xtal_freq", "rtc_clk_xtal_freq_get"][..],
            vec![vec![ASSERT.0], vec![ASSERT.0]],
        ),
    ] {
        let s = set_of(&named(names)).unwrap();
        assert!(s.members.iter().all(|m| m.outcome.accepted()), "{names:?}");
        let st: Vec<Vec<u32>> = s.members.iter().map(|m| m.record.stop_addrs()).collect();
        assert_eq!(st, want, "{names:?}");
    }
}

/// (Unit U20c, design question 8 (a)) An assumed callee may stop: its screen ends the path at the
/// call to `__assert_func`, the assumption lists it, the caller holds it, and the module states
/// `MeetsStop` of the assumed callee (`Prog.okAS`).
#[test]
fn an_assumed_callee_may_stop() {
    let s = nocompiler_typed::rv32::check_set_assuming(
        &elf(),
        &[("esp_clk_xtal_freq", ann("esp_clk_xtal_freq").as_str())],
        &[(
            "rtc_clk_xtal_freq_get",
            ann("rtc_clk_xtal_freq_get").as_str(),
        )],
    )
    .unwrap();
    let want = vec![(ASSERT.0, ASSERT.1.to_string())];
    assert_eq!(s.assumed[0].stops, want);
    assert_eq!(s.members[0].record.stops, want);
    assert!(s.members[0].outcome.accepted());
    assert!(
        s.assumed[0]
            .show()
            .ends_with("(stops __assert_func@0x40804036)")
    );
    let w =
        nocompiler_typed::rv32::witness::find(&s.members[0].record, &s.members[0].code).unwrap();
    let text = nocompiler_typed::rv32::lean::set_module(
        &[nocompiler_typed::rv32::lean::Member {
            f: &s.members[0].record,
            witness: &w,
        }],
        &s.assumed,
        &s.image,
        "RV32Prove.t",
    );
    assert!(
        text.contains(nocompiler_typed::rv32::lean::ASSUME_STOP_HYP),
        "{text}"
    );
    assert!(text.contains("Prog.okAS code assumed prog"), "{text}");
    assert!(text.contains("× List NoCompiler.RV32.Word) :=\n  [(0x40800d6a#32, asig_0, [(0x40800d6a#32, 44)], [0x40804036#32])]"), "{text}");
    let stops = vec![vec![ASSERT.0]];
    assert_eq!(
        nocompiler_typed::rv32::lean::audit_set(
            &text,
            &stops,
            &vec![false; stops.len()],
            &s.assumed
        ),
        Ok(())
    );
    // the audit pins the assumed callee's stops
    let bad = text.replace("[0x40804036#32])]", "[0x40803fc0#32])]");
    assert!(
        nocompiler_typed::rv32::lean::audit_set(
            &bad,
            &stops,
            &vec![false; stops.len()],
            &s.assumed
        )
        .is_err()
    );
}

// ---- unit U22a: a call lends a callee a range of an argument borrow ----

/// The firmware's systimer_hal_init lends its 4 bytes `hal` to the ROM's function of the same name
/// (`rom:systimer_hal_init`, through the jump-table entry): accepted, and each refusal of `lendOk`
/// with its message; the ROM function assumed instead is refused (design question 5).
#[test]
fn a_call_lends_a_range_of_an_argument_borrow() {
    let elf = elf();
    let hal = ann("systimer_hal_init");
    let callee = ann("systimer_hal_init.rom");
    let check = |caller: &str, callee: &str| {
        with_rom(
            &elf,
            &[
                ("systimer_hal_init", caller),
                ("rom:systimer_hal_init", callee),
            ],
            &[],
        )
        .unwrap()
    };
    let s = check(&hal, &callee);
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    let names: Vec<&str> = s.members.iter().map(|m| m.record.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "systimer_hal_init",
            "__call_systimer_hal_init",
            "rom:systimer_hal_init"
        ]
    );
    let bw = "borrow h ↦ bytes[4] rw";
    let refused = |caller: String, callee: &str| -> String {
        let s = check(&caller, callee);
        let m = s
            .members
            .iter()
            .find(|m| !m.outcome.accepted())
            .expect("the set was accepted");
        let r = &m.outcome.rejects[0];
        assert_eq!(r.rule, Rule::Call, "{}", r.msg);
        r.msg.clone()
    };
    for (caller, callee, want) in [
        (
            mutate(&hal, bw, "borrow h ↦ bytes[4] ro"),
            callee.clone(),
            "only a read-only borrow of this function holds it",
        ),
        (
            mutate(&hal, bw, "borrow h ↦ bytes[2] rw"),
            callee.clone(),
            "no argument borrow of this function is known to hold it",
        ),
        (
            mutate(&hal, bw, &format!("{bw}\n#:   global xTickCount ro")),
            callee.clone(),
            "which is not known to miss this function's global variable",
        ),
        (
            hal.clone(),
            mutate(&callee, bw, "borrow h ↦ bytes[4] rw, h + 2 ↦ bytes[2] ro"),
            "which are not known to be apart",
        ),
    ] {
        let msg = refused(caller, &callee);
        assert!(msg.contains(want), "{want}: {msg}");
    }
    // the caller says the range misses the global: accepted
    let apart = mutate(
        &mutate(&hal, bw, &format!("{bw}\n#:   global xTickCount ro")),
        "where  4 ∣ h",
        "where  4 ∣ h ∧ (h + 4 ≤ 1082167332 ∨ 1082167336 ≤ h)",
    );
    assert!(
        check(&apart, &callee)
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    let e = with_rom(
        &elf,
        &[("systimer_hal_init", hal.as_str())],
        &[("rom:systimer_hal_init", callee.as_str())],
    )
    .err()
    .unwrap();
    assert!(
        matches!(&e, (_, Failure::Assume { msg, .. }) if msg.contains("an assumed callee may borrow only global variables")),
        "{e:?}"
    );
}

// ---- unit U22c: a call lends a callee a range of the caller's stack ----

/// The ROM's watchdog HAL that esp_panic_handler_disable_timg_wdts calls, with the `.timg`
/// signatures (the registers TIMG0's or TIMG1's).
const WDT_TIMG: [&str; 3] = [
    "wdt_hal_write_protect_disable",
    "wdt_hal_disable",
    "wdt_hal_write_protect_enable",
];

/// esp_panic_handler_disable_timg_wdts lends two 8-byte contexts of its frame, read-only with the
/// fields `{0: int(i), 4: int(d)}`, to three ROM functions through their jump-table entries; the
/// callees' `i` and `d` are the types of the slots its stores made (unit U22c, `stackRange`,
/// `stackFieldsLent`, `fieldInst`): accepted. Refused: a callee's field that is not the slot's type,
/// and (the heuristic of question 4, outside the theorem) a callee that stores the address it is
/// lent, here the ROM's wdt_hal_write_protect_enable patched to store a0.
#[test]
fn a_call_lends_a_range_of_the_stack() {
    let elf = elf();
    let caller = ann("esp_panic_handler_disable_timg_wdts");
    let hal: Vec<(&str, String)> = WDT_TIMG
        .iter()
        .map(|n| (*n, ann(&format!("{n}.timg"))))
        .collect();
    let check = |rom: &nocompiler_typed::rv32::rom::Rom, hal: &[(&str, String)]| {
        let mut fns: Vec<(&str, &str)> =
            vec![("esp_panic_handler_disable_timg_wdts", caller.as_str())];
        fns.extend(hal.iter().map(|(n, a)| (*n, a.as_str())));
        nocompiler_typed::rv32::check_set_rom(&elf, Some(rom), &fns, &[]).unwrap()
    };
    let refused = |s: SetChecked| -> String {
        let m = s
            .members
            .iter()
            .find(|m| !m.outcome.accepted())
            .expect("the set was accepted");
        let r = &m.outcome.rejects[0];
        assert_eq!(
            m.record.name, "esp_panic_handler_disable_timg_wdts",
            "{}",
            r.msg
        );
        assert_eq!(r.rule, Rule::Call, "{}", r.msg);
        r.msg.clone()
    };
    let rom = rom();
    let s = check(&rom, &hal);
    assert!(
        s.members.iter().all(|m| m.outcome.accepted()),
        "{:?}",
        s.members
            .iter()
            .map(|m| &m.outcome.rejects)
            .collect::<Vec<_>>()
    );
    assert_eq!(s.members.len(), 7);
    // the callee's registers fixed at TIMG1's: the first context's slot at sp0 - 28 is TIMG0's
    let mut one = hal.clone();
    one[0].1 = mutate(
        &mutate(
            &mutate(&one[0].1, "[h, i, d]", "[h, i]"),
            "4: int(d)",
            "4: int(0x60009000)",
        ),
        " ∧ 0x60008000 ≤ d ∧ d ≤ 0x60009000 ∧ 4 ∣ d",
        "",
    );
    let msg = refused(check(&rom, &one));
    assert!(
        msg.contains("a range of this function's stack, and the callee's field at + 4 is 1610649600, but this function's slot at sp0 - 28 is 1610645504"),
        "{msg}"
    );
    // wdt_hal_write_protect_enable's `sw zero, 100(a5)` (0x40020654) made `sw a0, 100(a5)`: it
    // stores the address it is lent, so its jump-table entry may keep it too
    let kept = nocompiler_typed::rv32::rom::Rom {
        path: rom.path.clone(),
        bytes: patched(&rom.bytes, 0x4002_0654, 0x06a7_a223),
    };
    let msg = refused(check(&kept, &hal));
    assert!(
        msg.contains("the callee calls `wdt_hal_write_protect_enable`, which stores a0 at 0x40020654, a word that holds the address of a range it borrows; the address of the stack is not lent to a callee that may keep it"),
        "{msg}"
    );
}

#[test]
fn queue_cursor_is_not_the_stack_item_address() {
    let check = |bytes: &[u8], copy: &str| {
        check_set(
            bytes,
            &[
                (
                    "prvNotifyQueueSetContainer",
                    &ann("prvNotifyQueueSetContainer.item"),
                ),
                ("prvCopyDataToQueue", copy),
                ("memcpy", &ann("memcpy.variant")),
                (
                    "uxTaskGetNumberOfTasks",
                    &ann("uxTaskGetNumberOfTasks.sched"),
                ),
            ],
        )
        .unwrap()
    };
    let bytes = elf();
    let copy = ann("prvCopyDataToQueue.item");
    let ok = check(&bytes, &copy);
    for m in &ok.members {
        assert!(
            m.outcome.accepted(),
            "{}: {:?}",
            m.record.name,
            m.outcome.rejects
        );
    }
    // Replace lw s1,56(a0) with mv s1,a1. The count store now leaks
    // src + 1 in addition to the legitimate cursor stores.
    let leak = patched(&bytes, 0x4080_4a02, 0xc422_84ae);
    // Keep the count store unrelated (sw s0,56(s0)), then replace
    // lw a5,0(s0) with mv a5,s1. Only the last cursor store leaks src.
    let late = patched(
        &patched(&leak, 0x4080_4a14, 0x40b2_dc00),
        0x4080_4a4a,
        0xc05c_87a6,
    );
    for rejected in [
        check(&leak, &copy),
        check(&late, &copy),
        check(&bytes, &ann("prvCopyDataToQueue.queue")),
    ] {
        let caller = rejected
            .members
            .iter()
            .find(|m| m.record.name == "prvNotifyQueueSetContainer")
            .unwrap();
        assert!(
            rejected
                .members
                .iter()
                .skip(1)
                .all(|m| m.outcome.accepted())
        );
        let why = &caller.outcome.rejects[0];
        assert_eq!(why.offset, Some(0x36));
        assert_eq!(why.rule, Rule::Call);
        assert!(why.msg.contains("may keep it"), "{}", why.msg);
    }
}

// ---- unit U22b: a call lends a callee word fields ----

/// The ROM's watchdog HAL that the task watchdog's functions call, by name.
const WDT_HAL: [&str; 5] = [
    "wdt_hal_write_protect_disable",
    "wdt_hal_write_protect_enable",
    "wdt_hal_feed",
    "wdt_hal_enable",
    "wdt_hal_handle_intr",
];

/// esp_task_wdt_impl_timer_feed lends its 8 bytes `obj->hal` with their fields `{0: int(i), 4:
/// int(0x60008000)}` to three ROM functions through their jump-table entries, whose `i` no register
/// gives (unit U22b, `fieldInst`): accepted, and each refusal of the rule with its message; a
/// read-write range lent over a field is refused, beside it accepted; the callees that would write
/// PAU or LP_WDT through a field are refused by `ioDeny` (docs/rv32/u22-callee-cap-design.md, the
/// end check of U22b).
#[test]
fn a_call_lends_word_fields() {
    let elf = elf();
    let feed = ann("esp_task_wdt_impl_timer_feed");
    let hal: Vec<(&str, String)> = WDT_HAL[..3].iter().map(|n| (*n, ann(n))).collect();
    let check = |caller: &str, hal: &[(&str, String)]| {
        let mut fns: Vec<(&str, &str)> = vec![("esp_task_wdt_impl_timer_feed", caller)];
        fns.extend(hal.iter().map(|(n, a)| (*n, a.as_str())));
        with_rom(&elf, &fns, &[])
    };
    let s = check(&feed, &hal).unwrap();
    assert!(
        s.members.iter().all(|m| m.outcome.accepted()),
        "{:?}",
        s.members
            .iter()
            .map(|m| &m.outcome.rejects)
            .collect::<Vec<_>>()
    );
    assert_eq!(s.members.len(), 7);
    // the set's first refusal: (function, rule, message)
    let first = |r: Result<SetChecked, SetError>| -> (String, Rule, String) {
        match r {
            Ok(s) => {
                let m = s
                    .members
                    .iter()
                    .find(|m| !m.outcome.accepted())
                    .expect("the set was accepted");
                let r = &m.outcome.rejects[0];
                (m.record.name.clone(), r.rule, r.msg.clone())
            }
            Err((name, Failure::Record { rejects, .. })) => {
                (name, rejects[0].rule, rejects[0].msg.clone())
            }
            Err(e) => panic!("{e:?}"),
        }
    };
    let refused = |r: Result<SetChecked, SetError>| -> String {
        let (name, rule, msg) = first(r);
        assert_eq!(name, "esp_task_wdt_impl_timer_feed", "{msg}");
        assert_eq!(rule, Rule::Call, "{msg}");
        msg
    };
    // the caller has no fields: nothing gives the callee's `i`
    let bare = mutate(
        &feed,
        "bytes[8] ro {0: int(i), 4: int(0x60008000)}",
        "bytes[8] ro",
    );
    let msg = refused(check(&bare, &hal));
    assert!(msg.contains("nor by a field of this function"), "{msg}");
    // the callee's field at + 4 is TIMG1's base, the caller's TIMG0's
    let mut one = hal.clone();
    one[2].1 = mutate(&one[2].1, "4: int(0x60008000)", "4: int(0x60009000)");
    let msg = refused(check(&feed, &one));
    assert!(msg.contains("but this function's field at o + 4"), "{msg}");
    // a read-write range lent over a field of the caller (systimer_hal_init's `hal`, U22a)
    let sys = ann("systimer_hal_init");
    let rom_sys = ann("systimer_hal_init.rom");
    let lend = |caller: &str| {
        with_rom(
            &elf,
            &[
                ("systimer_hal_init", caller),
                ("rom:systimer_hal_init", rom_sys.as_str()),
            ],
            &[],
        )
    };
    let bw = "borrow h ↦ bytes[4] rw";
    let (name, rule, msg) = first(lend(&mutate(
        &sys,
        bw,
        "borrow h ↦ bytes[8] rw {0: int(0)}",
    )));
    assert_eq!((name.as_str(), rule), ("systimer_hal_init", Rule::Call));
    assert!(
        msg.contains("is not known to miss this function's field word at h + 0"),
        "{msg}"
    );
    let beside = lend(&mutate(&sys, bw, "borrow h ↦ bytes[8] rw {4: int(0)}")).unwrap();
    assert!(beside.members.iter().all(|m| m.outcome.accepted()));
    // a range with fields lent read-write: not a range a call can lend
    let mut rw = hal.clone();
    rw[2].1 = mutate(&rw[2].1, "bytes[8] ro", "bytes[8] rw");
    let msg = refused(check(&mutate(&feed, "bytes[8] ro", "bytes[8] rw"), &rw));
    assert!(msg.contains("is read-write and has fields"), "{msg}");
    // the callees of PAU_instance and __esp_sys_init_fn_init_disable_rtc_wdt, with the fields their
    // callers would lend: a store through the field into PAU or LP_WDT (`ioDeny`)
    let pau = "#: fn pau_hal_set_regdma_wait_timeout [h, a, b]\n#:   in     a0: int(h), a1: int(a), a2: int(b)\n#:   borrow h ↦ bytes[4] ro {0: int(0x60093000)}\n#:   where  4 ∣ h ∧ 0 < a ∧ a < 1024 ∧ 0 < b ∧ b < 128\n#:   stack  0\n";
    let (_, rs, msg) = rejected("pau_hal_set_regdma_wait_timeout", pau);
    assert_eq!(rs[0], (Rule::Store, Some(0x28)));
    assert!(msg.contains("PAU"), "{msg}");
    let rwdt = mutate(
        &mutate(
            &mutate(&ann("wdt_hal_write_protect_disable"), "[h, i]", "[h]"),
            "{0: int(i), 4: int(0x60008000)}",
            "{0: int(0), 4: int(0x600B1C00)}",
        ),
        "4 ∣ h ∧ 1 ≤ i ∧ i ≤ 2",
        "4 ∣ h",
    );
    let (_, rule, msg) = first(with_rom(
        &elf,
        &[("wdt_hal_write_protect_disable", &rwdt)],
        &[],
    ));
    assert_eq!(rule, Rule::Store);
    assert!(msg.contains("LP_WDT"), "{msg}");
}

#[test]
fn returning_rw_loan_forgets_the_buffer_pointer() {
    let caller = "__bufio_fill_locked";
    let deps = [
        "__bufio_buffer_allocate_locked.slice",
        "calloc.default",
        "heap_caps_malloc_default.default",
        "heap_caps_malloc.default",
        "heap_caps_malloc_base.default",
        "heap_caps_aligned_alloc_base.default",
        "esp_heap_adjust_alignment_to_hw.default",
    ]
    .map(|stem| (stem.split_once('.').unwrap().0, ann(stem)));
    let check = |image: &[u8], contract: &str| {
        let mut pairs = vec![(caller, contract)];
        pairs.extend(deps.iter().map(|(name, text)| (*name, text.as_str())));
        match check_set(image, &pairs) {
            Ok(set) => {
                set.members
                    .into_iter()
                    .find(|m| m.record.name == caller)
                    .unwrap()
                    .outcome
                    .rejects
            }
            Err((name, Failure::Record { rejects, .. })) if name == caller => rejects,
            Err(e) => panic!("{e:?}"),
        }
    };
    let image = elf();
    let contract = ann("__bufio_fill_locked.slice");
    assert!(check(&image, &contract).is_empty());
    for bad in [
        mutate(&contract, " -> {}", ""),
        mutate(&contract, " rw ", " ro "),
    ] {
        assert!(
            check(&image, &bad)
                .iter()
                .any(|r| r.rule == Rule::Call && r.offset == Some(12))
        );
    }
    // Replace the result branch and li -1 with lw a0,48(s0). This word was lent
    // rw. The callee has no postcondition describing its value on return.
    let reload = patched(&image, 0x42008f64, 0x03042503);
    let any = mutate(&contract, "out a0: int(-1)", "out a0: int");
    assert!(check(&reload, &any).is_empty());
    let stale = mutate(&any, "out a0: int", "out a0: int(0)");
    assert!(check(&reload, &stale).iter().any(|r| r.rule == Rule::Ret));
}

#[test]
fn overwritten_entry_words_are_not_load_facts() {
    let run = |store: u16, load: u16, exit: &str, out: &str| {
        // sw/sb zero, 0(a0); lw/lbu/lhu a0, 0(a0); ret
        let code = nocompiler_rv::rv32_elf::Code {
            base: 0x42000000,
            halves: vec![store, 0x0005, load, 0x0005, 0x8082],
        };
        let text = format!(
            "#: fn clear [p] in a0: int(p) borrow p ↦ bytes[4] rw {{0: int(7)}}{exit} where 4 | p out a0: {out} stack 0"
        );
        check_code(code, "clear", &text).unwrap().outcome
    };
    for store in [0x2023, 0x0023] {
        for load in [0x2503, 0x4503, 0x5503] {
            let ok = run(store, load, " -> {}", "int");
            assert!(ok.accepted(), "{:?}", ok.rejects);
            let stale = run(store, load, " -> {}", "int(7)");
            assert!(stale.rejects.iter().any(|r| r.rule == Rule::Ret));
        }
    }
    for load in [0x2503, 0x4503, 0x5503] {
        assert!(run(0x2023, load, " -> {}", "int(0)").accepted());
        assert!(!run(0x0023, load, " -> {}", "int(0)").accepted());
    }
    for preserved in ["", " -> {0: int(7)}"] {
        let bad = run(0x2023, 0x2503, preserved, "int");
        assert!(bad.rejects.iter().any(|r| r.rule == Rule::Store));
    }
}

#[test]
fn a_partial_overwrite_invalidates_the_saved_word() {
    // sw zero,0(a0); sb a1,1(a0); lw a0,0(a0); ret
    let code = nocompiler_rv::rv32_elf::Code {
        base: 0x42000000,
        halves: vec![0x2023, 0x0005, 0x00a3, 0x00b5, 0x2503, 0x0005, 0x8082],
    };
    let ann = "#: fn update [p] in a0: int(p) borrow p ↦ bytes[4] rw {0: int(7)} -> {} where 4 | p out a0: int(0) stack 0";
    let bad = check_code(code, "update", ann).unwrap().outcome;
    assert!(bad.rejects.iter().any(|r| r.rule == Rule::Ret));
}

// ---- loops that may not end (unit U23b) ----

fn partial_fn(name: &str, is_partial: bool, extra: &str) -> Result<Checked, Failure> {
    check_code(
        partial::code(name).unwrap(),
        name,
        &partial::ann(name, is_partial, extra),
    )
}

/// A `partial` function's loop head needs no `decreases`; the record carries the placeholder
/// measure 0 and marks the head, and the loop's heads are what the output lists.
#[test]
fn a_partial_function_needs_no_measure() {
    let c = partial_fn("wait", true, "").unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    assert!(c.record.sig.partial);
    assert_eq!(c.record.spins(), vec![(0, partial::BASE)]);
    assert_eq!(
        nocompiler_typed::rv32::cli::loops_text(&c.record),
        format!("loops wait+0x0@{:#010x}", partial::BASE)
    );
    // without `partial` the `inv` needs `decreases`, and the message says how else
    match partial_fn("wait", false, "") {
        Err(Failure::Record { rejects, .. }) => {
            assert_eq!(rejects[0].rule, Rule::Annotation, "{rejects:?}");
            assert!(rejects[0].msg.contains("`partial`"), "{}", rejects[0].msg);
        }
        other => panic!("{:?}", other.map(|_| ())),
    }
    // with `decreases 0` and without `partial`, the edge does not lower the measure
    let text = mutate(
        &partial::ann("wait", false, ""),
        "#: inv [] a0: int(p)",
        "#: inv [] a0: int(p) decreases 0",
    );
    let c = check_code(partial::code("wait").unwrap(), "wait", &text).unwrap();
    assert_eq!(
        c.outcome.first,
        Some(First::Instr(0)),
        "{:?}",
        c.outcome.rejects
    );
    assert_eq!(c.outcome.rejects[0].rule, Rule::Rank);
    // the same with `partial`: the measure is not asked for, and the head is no spin
    let text = mutate(&text, "#: fn wait", "#: partial fn wait");
    let c = check_code(partial::code("wait").unwrap(), "wait", &text).unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    assert!(c.record.spins().is_empty());
}

/// (Design question 5 (v1)) A `partial` function with a live point from which no return is
/// reachable is refused, unless its signature says `ensures false`; the Lean checker would accept
/// the record (`First::NoExit` is no conjunct of `Fn.check`).
#[test]
fn a_partial_function_needs_an_exit_from_every_live_point() {
    let c = partial_fn("stuck", true, "").unwrap();
    assert_eq!(
        c.outcome.first,
        Some(First::NoExit),
        "{:?}",
        c.outcome.rejects
    );
    assert_eq!(
        c.outcome
            .rejects
            .iter()
            .map(|r| (r.rule, r.offset))
            .collect::<Vec<_>>(),
        vec![(Rule::Ret, Some(2))]
    );
    assert!(c.outcome.rejects[0].msg.contains("`ensures false`"));
    // where the loop is the only live path and the signature says `ensures false`: accepted
    let c = partial_fn("stuck", true, "#:   where  p = 1\n#:   ensures false\n").unwrap();
    assert!(c.outcome.accepted(), "{:?}", c.outcome.rejects);
    // `ensures false` with the return still live: the return cannot meet it
    let c = partial_fn("stuck", true, "#:   ensures false\n").unwrap();
    assert_eq!(
        c.outcome.first,
        Some(First::Instr(2)),
        "{:?}",
        c.outcome.rejects
    );
    // the waiting loop has an exit: accepted without `ensures false`
    assert!(partial_fn("wait", true, "").unwrap().outcome.accepted());
}

/// (Unit U23c) A `partial` callee needs a `partial` caller: a total caller is refused at the call
/// (closed set or assumed callee), and a `partial` caller is accepted with the callee listed in its
/// `partial_callees`.
#[test]
fn a_partial_callee_needs_a_partial_caller() {
    let callee = mutate(
        &ann("vPortEnterCritical"),
        "#: fn vPortEnterCritical",
        "#: partial fn vPortEnterCritical",
    );
    let total = ann("esp_crosscore_int_send");
    let caller = mutate(
        &total,
        "#: fn esp_crosscore_int_send",
        "#: partial fn esp_crosscore_int_send",
    );
    let rest = [
        ("vPortExitCritical", ann("vPortExitCritical")),
        (
            "vPortClearInterruptMaskFromISR",
            ann("vPortClearInterruptMaskFromISR"),
        ),
    ];
    let set = |first: &str| {
        let mut fns = vec![
            ("esp_crosscore_int_send", first.to_string()),
            ("vPortEnterCritical", callee.clone()),
        ];
        fns.extend(rest.iter().cloned());
        fns
    };
    let (name, rule, _, msg) = set_refused(&set(&total));
    assert_eq!(
        (name.as_str(), rule),
        ("esp_crosscore_int_send", Rule::Call),
        "{msg}"
    );
    assert!(
        msg.contains("`vPortEnterCritical` is `partial`") && msg.contains("must be `partial` too"),
        "{msg}"
    );
    let s = set_of(&set(&caller)).unwrap();
    assert!(s.members.iter().all(|m| m.outcome.accepted()));
    assert_eq!(
        s.members[0].record.partial_callees(),
        vec!["vPortEnterCritical"]
    );
    // the callee assumed: refused at the call from a total caller, accepted from a `partial` one
    let assumed = [("vPortEnterCritical", callee.as_str())];
    for (text, ok) in [(&total, false), (&caller, true)] {
        let s = nocompiler_typed::rv32::check_set_assuming(
            &elf(),
            &[
                ("esp_crosscore_int_send", text.as_str()),
                (rest[0].0, rest[0].1.as_str()),
                (rest[1].0, rest[1].1.as_str()),
            ],
            &assumed,
        )
        .unwrap();
        let m = &s.members[0];
        assert_eq!(m.outcome.accepted(), ok, "{:?}", m.outcome.rejects);
        if !ok {
            assert_eq!(m.outcome.rejects[0].rule, Rule::Call);
            assert!(m.outcome.rejects[0].msg.contains("`partial`"));
        }
    }
}

/// (Unit U23c) The text audit of a set module whose assumed callee is `partial`: the hypothesis says
/// `MeetsP` for a `partial` callee and `MeetsStop` for the others, the theorems come from
/// `Prog.soundALP`, and the module with the U20c hypothesis instead is refused.
#[test]
fn the_text_audit_of_a_module_with_a_partial_assumed_callee() {
    use nocompiler_typed::rv32::{lean, witness};
    let callee = mutate(
        &ann("vPortEnterCritical"),
        "#: fn vPortEnterCritical",
        "#: partial fn vPortEnterCritical",
    );
    let caller = mutate(
        &ann("esp_crosscore_int_send"),
        "#: fn esp_crosscore_int_send",
        "#: partial fn esp_crosscore_int_send",
    );
    let exit = ann("vPortExitCritical");
    let clear = ann("vPortClearInterruptMaskFromISR");
    let s = nocompiler_typed::rv32::check_set_assuming(
        &elf(),
        &[
            ("esp_crosscore_int_send", caller.as_str()),
            ("vPortExitCritical", exit.as_str()),
            ("vPortClearInterruptMaskFromISR", clear.as_str()),
        ],
        &[("vPortEnterCritical", callee.as_str())],
    )
    .unwrap();
    assert!(
        s.members.iter().all(|m| m.outcome.accepted()),
        "{:?}",
        s.members
            .iter()
            .map(|m| &m.outcome.rejects)
            .collect::<Vec<_>>()
    );
    let ws: Vec<witness::Witness> = s
        .members
        .iter()
        .map(|m| witness::find_in(&m.record, &s.image).unwrap())
        .collect();
    let parts: Vec<lean::Member> = s
        .members
        .iter()
        .zip(&ws)
        .map(|(m, w)| lean::Member {
            f: &m.record,
            witness: w,
        })
        .collect();
    let text = lean::set_module(&parts, &s.assumed, &s.image, "SetAssumeLoop");
    let stops: Vec<Vec<u32>> = s.members.iter().map(|m| m.record.stop_addrs()).collect();
    let partial: Vec<bool> = s.members.iter().map(|m| m.record.sig.partial).collect();
    assert_eq!(partial, vec![true, false, false]);
    assert_eq!(lean::audit_set(&text, &stops, &partial, &s.assumed), Ok(()));
    assert!(text.contains(lean::ASSUME_LOOP_HYP));
    assert!(text.contains("NoCompiler.RV32.Prog.soundALP code T assumed hA prog chk fn_0"));
    assert!(text.contains("NoCompiler.RV32.Prog.okAS code assumed prog = true"));
    // the U20c hypothesis (`MeetsStop` for every assumed callee) and its theorem
    let stop = text
        .replace(lean::ASSUME_LOOP_HYP, lean::ASSUME_STOP_HYP)
        .replace("Prog.soundALP", "Prog.soundASP");
    assert_ne!(stop, text);
    assert!(lean::audit_set(&stop, &stops, &partial, &s.assumed).is_err());
}

/// The text audit of a `partial` function's module: `MeetsP` with `def stops`, and `isPartial :=
/// true` in `def sig`. The same module read as a total function's, or a total function's read as a
/// `partial` one's, is refused, and so is a `partial` module whose `meets` says `Meets`.
#[test]
fn the_text_audit_of_a_partial_module() {
    use nocompiler_typed::rv32::{lean, witness};
    let c = partial_fn("wait", true, "").unwrap();
    let w = witness::find(&c.record, &c.code).unwrap();
    let text = lean::module(&c.record, &c.code, &c.outcome, Some(&w), "RV32Prove.fn");
    assert_eq!(lean::audit(&text, &[], true), Ok(()));
    for t in [lean::MEETS_P_THEOREM, lean::PROVED_P_THEOREM] {
        assert!(text.contains(t), "{t}");
    }
    assert!(text.contains("def stops : List NoCompiler.RV32.Word := []"));
    // read as a total function's
    assert!(lean::audit(&text, &[], false).is_err());
    // `isPartial := false` in `def sig` with the partial statements
    let flipped = text.replacen("isPartial := true }", "isPartial := false }", 1);
    assert_ne!(flipped, text);
    assert!(
        lean::audit(&flipped, &[], true)
            .unwrap_err()
            .contains("isPartial := true")
    );
    // a weaker or another statement than `MeetsP`
    let meets = text.replacen(
        "fn.check_soundP code T chk rfl",
        "fn.check_sound code T chk",
        1,
    );
    assert_ne!(meets, text);
    assert!(lean::audit(&meets, &[], true).is_err());
    // a total function's module read as a partial one's
    let total = accepted("nc_sum");
    let w = witness::find(&total.record, &total.code).unwrap();
    let text = lean::module(
        &total.record,
        &total.code,
        &total.outcome,
        Some(&w),
        "RV32Prove.fn",
    );
    assert!(lean::audit(&text, &[], true).is_err());
    assert_eq!(lean::audit(&text, &[], false), Ok(()));
}

#[test]
fn internal_auipc_jalr_is_not_a_batch_dependency() {
    // auipc t0,0; jalr zero,8(t0); ret
    let code = nocompiler_rv::rv32_elf::Code {
        base: 0x42000000,
        halves: vec![0x0297, 0, 0x8067, 0x0082, 0x8067, 0],
    };
    assert!(nocompiler_typed::rv32::call_targets(&code).is_empty());
}

#[test]
fn writable_depth_requires_the_entry_value_and_forgets_it_at_normal_and_tail_calls() {
    let mut fns = vec![
        (
            "__retarget_lock_release_recursive",
            ann("__retarget_lock_release_recursive.depth"),
        ),
        (
            "_lock_release_recursive",
            ann("_lock_release_recursive.depth"),
        ),
        ("lock_release_generic", ann("lock_release_generic.depth")),
        (
            "xQueueGiveMutexRecursive",
            ann("xQueueGiveMutexRecursive.depth"),
        ),
        (
            "xTaskGetCurrentTaskHandle",
            ann("xTaskGetCurrentTaskHandle.task"),
        ),
    ];
    fns.extend(named(&["xTaskGetSchedulerState", "check_lock_nonzero"]));
    assert!(
        set_of(&fns)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    for (index, offset) in [(0, 0xa), (1, 2), (2, 0x46)] {
        let mut subset = fns[index..].to_vec();
        for (from, to) in [
            ("int(2)", "int(3)"),
            ("rw {0: int(2)} -> {}", "rw {0: int(2)}"),
            ("rw {0: int(2)}", "ro {0: int(2)}"),
        ] {
            subset[0].1 = mutate(&fns[index].1, from, to);
            let (name, rule, pc, _) = set_refused(&subset);
            assert_eq!(
                (name.as_str(), rule, pc),
                (fns[index].0, Rule::Call, Some(offset))
            );
        }
    }
}

#[test]
fn forgotten_fields_allow_only_field_free_borrows_at_calls_and_tails() {
    let clear = ann("memset.tail12.rom");
    let free = ann("psa_free_key_slot.wipe");
    let run = |clear: &str, free: &str| {
        with_rom(
            &elf(),
            &[
                ("psa_wipe_key_slot", &ann("psa_wipe_key_slot.wipe")),
                (
                    "psa_remove_key_data_from_memory",
                    &ann("psa_remove_key_data_from_memory.empty"),
                ),
                ("rom:memset", clear),
                ("psa_free_key_slot", free),
            ],
            &[],
        )
    };
    assert!(
        run(&clear, &free)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    let needs_word = |s: &str| s.replace("] rw", "] rw {0: int(0)} -> {}");
    let bad_free = free
        .replacen("] rw", "] rw {0: int(0)} -> {}", 1)
        .replace("4 ∣ p", "4 ∣ p, p + 36 ≤ 0x40808eb0 ∨ 0x40808f68 ≤ p");
    for (result, offset) in [
        (run(&needs_word(&clear), &free), 0x3c),
        (run(&clear, &bad_free), 0x50),
    ] {
        let rejects = match result {
            Err((name, Failure::Record { rejects, .. })) => {
                assert_eq!(name, "psa_wipe_key_slot");
                rejects
            }
            Ok(set) => {
                set.members
                    .into_iter()
                    .find(|m| m.code.base == 0x420089a0)
                    .unwrap()
                    .outcome
                    .rejects
            }
            Err((name, error)) => panic!("{name}: {error:?}"),
        };
        let r = &rejects[0];
        assert_eq!(r.offset, Some(offset));
        assert_eq!(r.rule, Rule::Call);
        assert!(r.msg.contains("fields were forgotten"), "{}", r.msg);
    }
}

#[test]
fn special_word_paths_require_one_writable_byte_and_the_full_frame() {
    for (name, offset, frame) in [("__dtoa_engine", 0x84, 160), ("__dtox_engine", 0x26, 48)] {
        let contract = ann(&format!("{name}.words"));
        assert!(run(name, &contract).unwrap().outcome.accepted());
        let ro = mutate(&contract, "bytes[1] rw", "bytes[1] ro");
        assert_eq!(rejected(name, &ro).1[0], (Rule::Store, Some(offset)));
        let short = mutate(
            &contract,
            &format!("stack {frame}"),
            &format!("stack {}", frame - 16),
        );
        assert_eq!(rejected(name, &short).1[0], (Rule::Sp, Some(0)));
    }
}

#[test]
fn unmapping_zero_bytes_requires_a_positive_page_size() {
    let root = "mmu_hal_unmap_region";
    let cases = [
        (root, ann("mmu_hal_unmap_region.zero")),
        ("mmu_hal_pages_to_bytes", ann("mmu_hal_pages_to_bytes.zero")),
        (
            "mmu_hal_check_valid_ext_vaddr_region",
            ann("mmu_hal_check_valid_ext_vaddr_region.zero"),
        ),
    ];
    let set = set_of(&cases).unwrap();
    assert!(set.members.iter().all(|m| m.outcome.accepted()));
    for (index, from, to) in [(0, "a2: int(0)", "a2: int(1)"), (1, "1 ≤ r", "0 ≤ r")] {
        let mut bad = cases.clone();
        bad[index].1 = mutate(&bad[index].1, from, to);
        let (name, _, offset, _) = set_refused(&bad);
        assert_eq!(name, root);
        assert_eq!(offset, Some(0x84));
    }
}

#[test]
fn variadic_early_returns_require_the_guard_and_spill_frame() {
    for (name, guard, other, frame, expected) in [
        ("esp_log", "8 | x", "4 | x", 64, (Rule::Call, Some(0x26))),
        (
            "regdma_link_update_next",
            "int(0)",
            "int(4)",
            80,
            (Rule::Annotation, Some(0x78)),
        ),
    ] {
        let contract = ann(&format!("{name}.guard"));
        assert!(run(name, &contract).unwrap().outcome.accepted());
        let short = mutate(
            &contract,
            &format!("stack {frame}"),
            &format!("stack {}", frame - 16),
        );
        assert_eq!(rejected(name, &short).1[0], (Rule::Sp, Some(0)));
        let outside = mutate(&contract, guard, other);
        let (_, rule, offset, _) = set_refused(&[(name, outside)]);
        assert_eq!((rule, offset), expected);
    }
}

#[test]
fn duplicate_delay_symbols_require_exact_entry_addresses() {
    use nocompiler_rv::rv32_elf::function;
    let image = elf();
    assert!(function(&image, "delay_us").is_err());
    for bad in [
        "delay_us.at_0x4080714a",
        "delay_us.at_0x4080715e",
        "delay_us.at_0x4080714",
        "other.at_0x40807148",
    ] {
        assert!(function(&image, bad).is_err(), "{bad}");
    }
    for addr in [0x40807148, 0x40807286] {
        let name = format!("delay_us.at_0x{addr:08x}");
        let code = function(&image, &name).unwrap();
        assert_eq!(code.base, addr);
        assert_eq!(code.halves.len(), 11);
    }
}

#[test]
fn zero_padding_must_have_no_live_entry() {
    let accepts = |halves| {
        let code = nocompiler_rv::rv32_elf::Code {
            base: 0x40800000,
            halves,
        };
        check_code(code, "f", "#: fn f [] stack 0").is_ok_and(|c| c.outcome.accepted())
    };
    assert!(accepts(vec![0xa011, 0, 0x8082]));
    assert!(!accepts(vec![0xa009, 0, 0x8082]));
    assert!(!accepts(vec![1, 0, 0x8082]));
    assert!(!accepts(vec![0]));
    assert!(!accepts(vec![0xa011, 0xffff, 0x8082]));
    assert!(accepts(vec![0x0013, 0, 0x8082])); // upper half of addi
}

#[test]
fn mapping_zero_bytes_still_writes_a_word_and_needs_a_nonzero_page_size() {
    let root = "mmu_hal_map_region";
    let physical = "mmu_ll_check_valid_paddr_region.isra.0";
    let cases = [
        (root, ann("mmu_hal_map_region.zero")),
        (
            "mmu_hal_pages_to_bytes",
            ann("mmu_hal_pages_to_bytes.slice"),
        ),
        (physical, ann(physical)),
        (
            "mmu_hal_check_valid_ext_vaddr_region",
            ann("mmu_hal_check_valid_ext_vaddr_region.zero"),
        ),
    ];
    assert!(
        set_of(&cases)
            .unwrap()
            .members
            .iter()
            .all(|m| m.outcome.accepted())
    );
    for (index, from, to, expected) in [
        (0, "a4: int(0)", "a4: int(1)", 0x100),
        (0, "bytes[4]", "bytes[3]", 0x68),
        (1, "1 ≤ r", "0 ≤ r", 0x100),
    ] {
        let mut bad = cases.clone();
        bad[index].1 = mutate(&bad[index].1, from, to);
        let (name, _, offset, _) = set_refused(&bad);
        assert_eq!((name.as_str(), offset), (root, Some(expected)));
    }
}

#[test]
fn tls_copy_needs_both_complete_ranges() {
    let text = ann("memcpy.tls");
    assert!(run("memcpy", &text).unwrap().outcome.accepted());
    for (access, rule, offset) in [("ro", Rule::Load, 0x26), ("rw", Rule::Store, 0x2c)] {
        let short = mutate(
            &text,
            &format!("bytes[16] {access}"),
            &format!("bytes[15] {access}"),
        );
        assert_eq!(rejected("memcpy", &short).1[0], (rule, Some(offset)));
    }
}

#[test]
fn linked_memset_preserves_the_physical_domain_and_requires_exact_bytes() {
    let text = ann("memset.tls.rom");
    let functions = [("rom:memset", text.as_str())];
    let set = with_rom(&elf(), &functions, &[]).unwrap_or_else(|(n, e)| panic!("{n}: {e:?}"));
    assert!(!set.contiguous_single());
    assert!(set.members[0].outcome.accepted());
    assert_eq!(set.members[0].record.dom(), vec![(0x4003_678e, 168)]);
    let original = rom();
    // Replace the save or restore with a nop, keeping adjacent parcels intact.
    for (addr, changed) in [(0x4003_6822, 0x80e7_0001), (0x4003_6828, 0x17c1_0001)] {
        let bad = nocompiler_typed::rv32::rom::Rom {
            path: original.path.clone(),
            bytes: patched(&original.bytes, addr, changed),
        };
        if let Ok(set) = nocompiler_typed::rv32::check_set_rom(&elf(), Some(&bad), &functions, &[])
        {
            assert!(!set.members[0].outcome.accepted());
        }
    }
}

#[test]
fn read_only_stream_rejects_output_before_formatting() {
    let text = ann("__d_vfprintf.guard");
    assert!(run("__d_vfprintf", &text).unwrap().outcome.accepted());
    for (from, to, rule, offset) in [
        ("4: int(1)", "4: int(3)", Rule::Call, 0x98),
        ("20: int(1)", "20: int(0)", Rule::Call, 0x2a),
        ("stack 128", "stack 112", Rule::Sp, 0x2),
        ("int(-1)", "int(0)", Rule::Ret, 0x7a),
    ] {
        let bad = mutate(&text, from, to);
        let rejects = match run("__d_vfprintf", &bad) {
            Ok(c) => c.outcome.rejects,
            Err(Failure::Record { rejects, .. }) => rejects,
            Err(e) => panic!("{e:?}"),
        };
        assert_eq!((rejects[0].rule, rejects[0].offset), (rule, Some(offset)));
    }
}
