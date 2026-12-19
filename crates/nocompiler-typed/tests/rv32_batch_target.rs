use nocompiler_typed::rv32::{batch_target::suggest, check_set_rom, rom::Rom};

const ELF: &[u8] = include_bytes!("../../../tests/rv32/fixtures/esp32c61.elf");
const QMUL_ANN: &str = include_str!("../../../tests/rv32/fixtures/nc_qmul.ann");
const RESOLUTION_ANN: &str =
    include_str!("../../../tests/rv32/fixtures/esp_system_get_time_resolution.ann");

const TAIL: &str = "spi_flash_chip_generic_read_reg";
const TAIL_ANN: &str = "#: fn spi_flash_chip_generic_read_reg [c,h,t,x]
#:   in a0: int(c), a2: int(x)
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(0x4200626f)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64";

const CALL: &str = "spiflash_end_default";
const CALL_ANN: &str = "#: fn spiflash_end_default [c,h,x]
#:   in a0: int(c), a1: int(x)
#:   borrow c ↦ bytes[16] ro {8: int(h)}
#:   borrow h ↦ bytes[8] ro {4: int(0x408002c4)}
#:   where 4 ∣ c ∧ 4 ∣ h
#:   stack 32
[at .Lspiflash_end_default_4]
#: join a1: int
[at .Lspiflash_end_default_14]
#: join
[at .Lspiflash_end_default_1c]
#: join";

fn check_proposal(caller: &str, updated: &str, dep: (&str, &str), addr: u32) {
    let fns = [(caller, updated), dep];
    let set = check_set_rom(ELF, None, &fns, &[]).unwrap();
    assert_eq!(set.members[0].record.callees[0].entry, addr);
    for member in set.members {
        assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
    }
    assert!(suggest(ELF, None, &fns).is_none());
}

#[test]
fn proposes_a_tail_call_from_a_borrowed_field() {
    let (caller, updated, addr) = suggest(ELF, None, &[(TAIL, TAIL_ANN)]).unwrap();
    assert_eq!(caller, TAIL);
    assert_eq!(addr, 0x4200626e);
    assert_eq!(
        updated,
        format!("{TAIL_ANN}\n[at .L{TAIL}_8]\n#: target 0x4200626e\n")
    );
    check_proposal(&caller, &updated, ("nc_qmul", QMUL_ANN), addr);
}

#[test]
fn adds_a_linked_call_target_to_the_existing_join_block() {
    let original = CALL_ANN.replace('\n', "\r\n");
    let (caller, updated, addr) = suggest(ELF, None, &[(CALL, &original)]).unwrap();
    assert_eq!(caller, CALL);
    assert_eq!(addr, 0x408002c4);
    assert_eq!(
        updated,
        original.replace(
            "[at .Lspiflash_end_default_14]\r\n",
            "[at .Lspiflash_end_default_14]\r\n#: target 0x408002c4\r\n"
        )
    );
    check_proposal(
        &caller,
        &updated,
        ("esp_system_get_time_resolution", RESOLUTION_ANN),
        addr,
    );
}

#[test]
fn proposes_the_rom_stub_address_for_a_closed_set_with_its_implementation() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/rv32/fixtures/esp32c61_rev100_rom.elf"
    );
    let rom = Rom::read(path).unwrap();
    let rom_implementation = include_str!("../../../tests/rv32/fixtures/Cache_Get_Line_Size.ann");
    let before = TAIL_ANN.replace("0x4200626f", "0x40000614");
    assert!(suggest(ELF, None, &[(TAIL, &before)]).is_none());
    let (caller, updated, addr) = suggest(ELF, Some(&rom), &[(TAIL, &before)]).unwrap();
    assert_eq!(caller, TAIL);
    assert_eq!(addr, 0x40000614);
    let fns = [
        (TAIL, updated.as_str()),
        ("rom:Cache_Get_Line_Size", rom_implementation),
    ];
    let set = check_set_rom(ELF, Some(&rom), &fns, &[]).unwrap();
    assert_eq!(set.stubs, ["__call_Cache_Get_Line_Size"]);
    for member in set.members {
        assert!(member.outcome.accepted(), "{:?}", member.outcome.rejects);
    }
}

#[test]
fn leaves_an_unknown_field_unresolved() {
    let unknown = TAIL_ANN
        .replace("[c,h,t,x]", "[c,h,t,x,target_addr]")
        .replace("int(0x4200626f)", "int(target_addr)");
    let fns = [(TAIL, unknown.as_str()), ("nc_qmul", QMUL_ANN)];
    let set = check_set_rom(ELF, None, &fns, &[]).unwrap();
    let caller = set.members.iter().find(|m| m.record.name == TAIL).unwrap();
    assert!(
        caller
            .outcome
            .rejects
            .iter()
            .any(|r| { r.offset == Some(8) && r.msg.contains("not a known constant") })
    );
    assert!(suggest(ELF, None, &fns).is_none());
}

#[test]
fn leaves_a_callback_loaded_from_a_global_unresolved() {
    let fns = [(
        "mbedtls_free",
        "#: fn mbedtls_free []
#:   in gp: int(__global_pointer$)
#:   global mbedtls_free_func ro
#:   stack 0",
    )];
    let set = check_set_rom(ELF, None, &fns, &[]).unwrap();
    let rejects = &set.members[0].outcome.rejects;
    assert_eq!(rejects.len(), 1, "{rejects:?}");
    assert_eq!(rejects[0].offset, Some(4));
    assert!(
        rejects[0].msg.contains("not a known constant"),
        "{rejects:?}"
    );
    assert!(suggest(ELF, None, &fns).is_none());
}
