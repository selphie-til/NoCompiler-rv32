#[path = "../../nocompiler-rv/tests/elfbuild/mod.rs"]
mod elfbuild;

use nocompiler_rv::elf::{EM_RISCV, ET_EXEC, STT_FUNC};
use nocompiler_typed::rv32::{
    batch_infer::{infer, proposals},
    check_function,
};

const FIRMWARE: &[u8] = include_bytes!("../../../tests/rv32/fixtures/esp32c61.elf");

fn fixture(words: &[u32]) -> Vec<u8> {
    let data: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let start = 0x4200_0000;
    let size = data.len() as u64;
    elfbuild::build(
        false,
        ET_EXEC,
        EM_RISCV,
        1,
        &[elfbuild::Sec {
            name: ".text",
            kind: elfbuild::PROGBITS,
            flags: elfbuild::AX,
            addr: start,
            data,
        }],
        &[elfbuild::Sym {
            name: "f",
            value: start,
            size,
            kind: STT_FUNC,
            shndx: 1,
        }],
    )
}

fn accepted(elf: &[u8], symbol: &str, required: &[&str]) -> String {
    let candidates = infer(elf, symbol).unwrap();
    let mut rejects = Vec::new();
    for candidate in &candidates {
        if !required.iter().all(|part| candidate.contains(part)) {
            continue;
        }
        match check_function(elf, symbol, candidate) {
            Ok(checked) if checked.outcome.accepted() => return candidate.clone(),
            Ok(checked) => rejects.push(format!("{candidate}\n{:?}", checked.outcome.rejects)),
            Err(error) => rejects.push(format!("{candidate}\n{error:?}")),
        }
    }
    panic!(
        "{symbol}: no accepted candidate containing {required:?}\n{candidates:#?}\n{rejects:#?}"
    );
}

#[test]
fn baseline_is_first_and_candidates_are_deterministic() {
    let candidates = infer(FIRMWARE, "nc_qmul").unwrap();
    assert_eq!(candidates[0], "#: fn nc_qmul [] stack 0\n");
    assert!(candidates.len() <= 8);
    assert_eq!(candidates, infer(FIRMWARE, "nc_qmul").unwrap());
    accepted(FIRMWARE, "nc_qmul", &["[] stack 0"]);
    assert!(infer(FIRMWARE, "no_such_symbol").is_err());
    assert!(infer(b"", "nc_qmul").is_err());
}

#[test]
fn stack_and_join_from_a_branching_leaf() {
    // addi sp,sp,-16; beqz a0,+8; addi a1,zero,1; addi sp,sp,16; ret
    let elf = fixture(&[
        0xff01_0113,
        0x0005_0463,
        0x0010_0593,
        0x0101_0113,
        0x0000_8067,
    ]);
    accepted(&elf, "f", &["stack 16", "[at .Lf_c]\n#: join"]);
}

#[test]
fn backward_jump_into_a_shared_tail_gets_a_join() {
    // beqz a0,tail; j alternate; tail: ret; alternate: j tail
    let elf = fixture(&[0x0005_0463, 0x0080_006f, 0x0000_8067, 0xffdf_f06f]);
    accepted(&elf, "f", &["[at .Lf_8]\n#: join"]);
}

#[test]
fn join_preserves_a_constant_range_without_restricting_inputs() {
    // a1 = a0 == 0 ? 2 : 1; if (a1 == 0) load from zero; ret
    let elf = fixture(&[
        0x0005_0663,
        0x0010_0593,
        0x0080_006f,
        0x0020_0593,
        0x0005_8463,
        0x0000_8067,
        0x0000_2503,
        0x0000_8067,
    ]);
    accepted(
        &elf,
        "f",
        &["fn f [] stack 0", "#: join [", "1 <= j4r11 <= 2"],
    );
}

#[test]
fn firmware_backward_joins_keep_mmio_field_proposals_separate() {
    for (symbol, offset) in [
        ("spi_flash_hal_gpspi_configure_host_io_mode", "78"),
        ("spi_flash_hal_configure_host_io_mode", "a2"),
    ] {
        let (candidates, field) = proposals(FIRMWARE, symbol).unwrap();
        let field = field.unwrap();
        let join = format!("[at .L{symbol}_{offset}]\n#: join");
        assert!(field.contains(&join));
        assert!(field.contains("{0: int(field0)}"));
        assert!(candidates.iter().any(|s| s.contains(&join) && s != &field));
        assert!(
            candidates
                .iter()
                .filter(|&s| s != &field)
                .all(|s| !s.contains("field0"))
        );
    }
}

#[test]
fn firmware_shared_tail_preserves_the_flash_size_store() {
    for (symbol, offset) in [
        ("spi_flash_chip_gd_detect_size", "1a"),
        ("spi_flash_chip_generic_detect_size", "26"),
    ] {
        let join = format!("[at .L{symbol}_{offset}]\n#: join");
        accepted(
            FIRMWARE,
            symbol,
            &["arg0 + 24 ↦ bytes[4] ro", "arg1 ↦ bytes[4] rw", &join],
        );
    }
}

#[test]
fn named_globals_and_gp_from_the_image() {
    accepted(FIRMWARE, "xTaskGetTickCount", &["global xTickCount ro"]);
    accepted(
        FIRMWARE,
        "modem_clock_device_context",
        &["gp: int(__global_pointer$)", "global dev.1 rw"],
    );
}

#[test]
fn branch_bounded_table_index_uses_the_named_object() {
    accepted(
        FIRMWARE,
        "panic_arch_fill_info",
        &[
            "global reason.0 ro",
            "arg0 ↦ bytes[140] ro",
            "arg1 ↦ bytes[28] rw",
        ],
    );
}

#[test]
fn borrow_covers_the_accessed_subrange() {
    let candidate = accepted(
        FIRMWARE,
        "vListInitialiseItem",
        &["arg0 + 16 ↦ bytes[4] rw"],
    );
    assert!(candidate.contains("4 | (arg0)"));
}

#[test]
fn an_index_added_to_a_device_or_image_address_is_not_a_ram_borrow() {
    for lui in [0x6000_55b7, 0x4200_05b7] {
        // lui a1, base; add a1,a1,a0; lw a0,0(a1); ret
        let elf = fixture(&[lui, 0x00a5_85b3, 0x0005_a503, 0x0000_8067]);
        let candidates = infer(&elf, "f").unwrap();
        assert!(
            candidates.iter().all(|s| !s.contains("borrow")),
            "{candidates:?}"
        );
    }
}

#[test]
fn loaded_pointer_uses_a_symbolic_word_field() {
    // lw a1,4(a0); lw a0,0(a1); ret
    let elf = fixture(&[0x0045_2583, 0x0005_a503, 0x0000_8067]);
    let candidates = infer(&elf, "f").unwrap();
    let plain = candidates
        .iter()
        .position(|s| s.contains("arg0 + 4 ↦ bytes[4] ro"))
        .unwrap();
    let field = candidates
        .iter()
        .position(|s| s.contains("{0: int(field0)}"))
        .unwrap();
    assert!(plain < field);
    accepted(&elf, "f", &["{0: int(field0)}", "field0 ↦ bytes[4] ro"]);
}

#[test]
fn bounded_index_loop_gets_a_measure_and_a_scaled_borrow() {
    accepted(
        FIRMWARE,
        "nc_sum",
        &["arg0 ↦ bytes[4*arg1] ro", "decreases arg1 - i"],
    );
}

#[test]
fn bottom_test_bounds_a_fixed_size_buffer() {
    // i = 0; n = 4; do { load arg0[4*i]; i++; } while (i != n).
    let elf = fixture(&[
        0x0000_0593,
        0x0040_0613,
        0x0025_9693,
        0x00a6_86b3,
        0x0006_a703,
        0x0015_8593,
        0xfec5_98e3,
        0x0000_8067,
    ]);
    accepted(&elf, "f", &["arg0 ↦ bytes[16] ro", "decreases 4 - i"]);
}

#[test]
fn countdown_bounds_a_fixed_size_buffer() {
    // i = 4; do { --i; load arg0[4*i]; } while (i != 0).
    let elf = fixture(&[
        0x0040_0593,
        0xfff5_8593,
        0x0025_9693,
        0x00a6_86b3,
        0x0006_a703,
        0xfe05_98e3,
        0x0000_8067,
    ]);
    accepted(&elf, "f", &["arg0 ↦ bytes[16] ro", "decreases i - 0"]);
}

#[test]
fn countdown_accepts_zero_length_at_entry() {
    // while (a1 != 0) { --a1; load arg0[4*a1]; }
    let elf = fixture(&[
        0x0005_8c63,
        0xfff5_8593,
        0x0025_9693,
        0x00a6_86b3,
        0x0006_a703,
        0xfedf_f06f,
        0x0000_8067,
    ]);
    accepted(
        &elf,
        "f",
        &[
            "arg0 ↦ bytes[4*arg1] ro",
            "0 <= arg1 < 2^32",
            "decreases i - 0",
        ],
    );
}

#[test]
fn guarded_bottom_test_needs_no_nonzero_input_requirement() {
    // if (a1 == 0) return; do { --a1; load arg0[4*a1]; } while (a1 != 0).
    let elf = fixture(&[
        0x0005_8c63,
        0xfff5_8593,
        0x0025_9693,
        0x00a6_86b3,
        0x0006_a703,
        0xfe05_98e3,
        0x0000_8067,
    ]);
    accepted(
        &elf,
        "f",
        &[
            "arg0 ↦ bytes[4*arg1] ro",
            "0 <= arg1 < 2^32",
            "0 < i <= arg1",
        ],
    );
}

#[test]
fn path_that_skips_the_update_has_no_inferred_measure() {
    // i = 4; do { if (arg0 != 0) --i; } while (i != 0).
    let elf = fixture(&[
        0x0040_0593,
        0x0005_0463,
        0xfff5_8593,
        0xfe05_9ce3,
        0x0000_8067,
    ]);
    assert!(
        infer(&elf, "f")
            .unwrap()
            .iter()
            .all(|candidate| !candidate.contains("decreases"))
    );
}

#[test]
fn firmware_loop_infers_the_pointer_recurrence_and_early_exit_store() {
    let candidate = accepted(
        FIRMWARE,
        "esp_register_shutdown_handler",
        &["global shutdown_handlers rw", "a4: int(", "decreases 5 - i"],
    );
    assert!(!candidate.contains("borrow"), "{candidate}");
}

#[test]
fn polling_is_not_turned_into_a_partial_contract() {
    // lw a1,0(a0); bnez a1,-4; ret
    let elf = fixture(&[0x0005_2583, 0xfe05_9ee3, 0x0000_8067]);
    let candidates = infer(&elf, "f").unwrap();
    assert!(candidates.iter().all(|text| {
        !text.contains("partial") && !text.contains("#: inv") && !text.contains("decreases")
    }));
}

#[test]
fn null_test_does_not_get_an_unconditional_borrow() {
    // beqz a0,+8; lw a0,0(a0); ret
    let elf = fixture(&[0x0005_0463, 0x0005_2503, 0x0000_8067]);
    accepted(
        &elf,
        "f",
        &["arg0 ↦ bytes[size0] ro", "arg0 = 0 ∧ size0 = 0"],
    );
    assert!(
        infer(&elf, "f")
            .unwrap()
            .iter()
            .all(|s| !s.contains("borrow") || s.contains("size0 = 0"))
    );
}

#[test]
fn null_guard_does_not_survive_a_join_with_the_null_path() {
    // beqz a0,+8; nop; lw a0,0(a0); ret
    let elf = fixture(&[0x0005_0463, 0x0000_0013, 0x0005_2503, 0x0000_8067]);
    assert!(
        infer(&elf, "f")
            .unwrap()
            .iter()
            .all(|s| !s.contains("borrow"))
    );
}

#[test]
fn firmware_null_pointer_uses_an_empty_borrow() {
    accepted(
        FIRMWARE,
        "module_runtime_attach",
        &["arg0 + 20 ↦ bytes[size0] ro", "arg0 = 0 ∧ size0 = 0"],
    );
}

#[test]
fn terminal_abort_and_assert_paths_have_no_normal_exit() {
    for (name, stop) in [
        ("spi_timing_get_flash_timing_param", "abort"),
        ("intr_get_item.part.0", "__assert_func"),
        ("regdma_find_module_link_head.part.0", "__assert_func"),
    ] {
        let candidates = infer(FIRMWARE, name).unwrap();
        let text = candidates
            .iter()
            .find(|s| s.contains("ensures false"))
            .unwrap();
        let set = nocompiler_typed::rv32::check_set(FIRMWARE, &[(name, text)]).unwrap();
        let member = &set.members[0];
        assert!(member.outcome.accepted(), "{:?}", member.outcome);
        assert_eq!(member.record.stops.len(), 1);
        assert_eq!(member.record.stops[0].1, stop);
    }
    for name in ["nc_sum", "realtime_getres"] {
        assert!(
            !infer(FIRMWARE, name)
                .unwrap()
                .iter()
                .any(|s| s.contains("ensures false"))
        );
    }
}
