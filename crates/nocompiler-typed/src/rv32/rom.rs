//! The ESP32-C61 mask ROM as a second input (unit U17a, docs/rv32/u17-rom-design.md option (b)):
//! `--rom ROM.elf` gives the bytes of the ROM functions, which join a closed set (`proved`) or are
//! assumed (`--assume`, `proved_assuming`) like the functions of the firmware image.
//!
//! The only ROM image accepted is the one whose sha256 is [`SHA256`], `esp32c61_rev100_rom.elf` of
//! esp-rom-elfs 20260528 (the version ESP-IDF v6.1.1 pins). That the chip's mask ROM holds these
//! bytes is the assumption ROM-1 of docs/isa/trust.md; the result names the file and its sha256.
//!
//! Firmware calls a ROM function through its jump-table entry (`rv32_elf::stub`): the set gets that
//! entry as a 4-byte function with the implementation's signature, which tail-calls the
//! implementation (`mod.rs`). The functions that reset the chip return in the model but not on the
//! chip; they are refused by address ([`noreturn`]).
//!
//! (Unit U17b, question 7 (a′) of the design) A `global SYM ro|rw` line may name an object of the ROM
//! image ([`Rom::global`]): one in the ROM's data, [`DATA`], `rw` only at or above [`HEAP_END`], or
//! one in the mask ROM outside its code, `ro` only. Which, and whether `rw` is allowed, is decided by
//! the object's address; the ROM image's section flags do not say what the memory is (its `.data_*`
//! sections are not `SHF_ALLOC`, its `.rodata.interface` in the mask ROM is `SHF_WRITE`).

use std::ops::Range;

use sha2::{Digest, Sha256};

use super::ann::GlobalObj;
use nocompiler_rv::rv32_elf::{Code, function};

/// The file name of the one ROM image accepted, for the messages.
pub const FILE: &str = "esp32c61_rev100_rom.elf";

/// The sha256 of [`FILE`] (tests/rv32/fixtures/esp32c61_rev100_rom.txt).
pub const SHA256: &str = "c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e";

/// The ROM functions that reset the chip, and so never return on it, though their bytes return
/// (`software_reset` sets bit 31 of an LP_AON register and `ret`s): refused by name (question 6
/// (a) of the design), with the names of their jump-table entries. The firmware's names for the
/// same entries (`esp_rom_software_reset_system`, `esp_rom_software_reset_cpu`) are absolute
/// symbols at these entries' addresses.
pub const NORETURN: [&str; 4] = [
    "software_reset",
    "software_reset_cpu",
    "__call_software_reset",
    "__call_software_reset_cpu",
];

/// The ROM's data in SRAM (`SOC_ROM_STACK_START` up to the end of SRAM, ESP-IDF's `soc.h`): the
/// objects of the ROM image's `.data_*` and `.bss_*` sections.
pub const DATA: Range<u32> = 0x4084_E670..0x4085_0000;

/// `dram0_rtos_reserved_start` of this ROM's layout table (`ets_rom_layout`; the ROM image's symbol
/// `_dram0_rtos_reserved_start`): ESP-IDF keeps [`DATA`] from here up reserved for the ROM after
/// start-up and gives the part below to the heap (`memory_layout_utils.c`), so a ROM object with a
/// byte below it is `ro` only.
pub const HEAP_END: u32 = 0x4084_F5C8;

/// The mask ROM (`SOC_DROM_MASK_LOW..SOC_DROM_MASK_HIGH`): an object here, outside the ROM's code
/// sections (`__clz_tab` in `.rodata`), is `ro` only, since no store changes it.
pub const MASK: Range<u32> = 0x4000_0000..0x4004_0000;

/// The `--rom` image: its bytes, and where it came from.
pub struct Rom {
    pub path: String,
    pub bytes: Vec<u8>,
}

/// Exact bodies accepted with save_0/restore_0, as in Lean's Fn.romBody.
pub(super) fn frame_body(entry: u32) -> Option<&'static [u16]> {
    match entry {
        0x4002_50d6 => Some(&[
            0xf2ef, 0x64d0, 0xa0ef, 0xc40f, 0x3513, 0x0015, 0xf06f, 0x6650,
        ]),
        0x4002_5340 => Some(&[
            0xf2ef, 0x3e30, 0x1141, 0x842a, 0x0493, 0x07f0, 0x8522, 0xc62e, 0x30ef, 0x4ee1, 0x45b2,
            0xebe3, 0xfea4, 0x8522, 0x30ef, 0x6501, 0x4501, 0x0141, 0xf06f, 0x3e30,
        ]),
        0x4002_5368 => Some(&[
            0xf2ef, 0x3bb0, 0x842a, 0x8522, 0x30ef, 0x4ce1, 0xfd6d, 0xf06f, 0x3d10,
        ]),
        _ => None,
    }
}

pub(super) const FRAME_HELPERS: [&str; 2] = ["__riscv_save_0", "__riscv_restore_0"];

/// The fixed save and restore code of the supported ROM caller, read from the input ELF.
pub(super) struct StackFrame {
    pub segs: [Code; 2],
}

impl Rom {
    pub(super) fn stack_frame(&self, code: &Code) -> Result<Option<StackFrame>, String> {
        let Some(body) = frame_body(code.base) else {
            return Ok(None);
        };
        if code.halves != body {
            return Err(format!(
                "ROM frame caller at {:#010x} must have the expected bytes",
                code.base
            ));
        }
        let read = |name, addr, halves: [u16; 6]| {
            let helper = function(&self.bytes, name)?;
            if helper.base != addr || helper.halves != halves {
                return Err(format!(
                    "ROM frame helper `{name}` must have the expected bytes at {addr:#010x}"
                ));
            }
            Ok(helper)
        };
        let save = read(
            FRAME_HELPERS[0],
            0x4003_4f22,
            [0x1141, 0xc04a, 0xc226, 0xc422, 0xc606, 0x8282],
        )?;
        let restore = read(
            FRAME_HELPERS[1],
            0x4003_4f46,
            [0x4902, 0x4492, 0x4422, 0x40b2, 0x0141, 0x8082],
        )?;
        Ok(Some(StackFrame {
            segs: [save, restore],
        }))
    }

    /// Read `path` and check its sha256 against [`SHA256`].
    pub fn read(path: &str) -> Result<Rom, String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let got = hex(&Sha256::digest(&bytes));
        if got != SHA256 {
            return Err(format!(
                "{path}: [rom] sha256 {got} is not that of {FILE} ({SHA256}), the only ROM image accepted (docs/isa/trust.md, ROM-1)"
            ));
        }
        Ok(Rom {
            path: path.to_string(),
            bytes,
        })
    }

    /// The object `name` of the ROM image for a `global` line (unit U17b): exactly one sized
    /// `STT_OBJECT` symbol of that name, inside its section, whose bytes are all in [`DATA`] or all
    /// in [`MASK`] in a section that is not executable. `rw` is refused (the reason is
    /// [`GlobalObj::ro_only`]) for a byte below [`HEAP_END`] and for the mask ROM.
    pub fn global(&self, name: &str) -> Result<GlobalObj, String> {
        let o = nocompiler_rv::rv32_elf::object_in_section(&self.bytes, name)?;
        let (lo, hi) = (u64::from(o.addr), u64::from(o.addr) + u64::from(o.size));
        let within = |r: &Range<u32>| u64::from(r.start) <= lo && hi <= u64::from(r.end);
        let ro_only = if within(&DATA) {
            (lo < u64::from(HEAP_END)).then(|| {
                format!(
                    "{name} [{lo:#x}, {hi:#x}) is ROM data below {HEAP_END:#x} (dram0_rtos_reserved_start), which ESP-IDF gives to the heap after start-up, so a store there would write the heap: `ro` only"
                )
            })
        } else if within(&MASK) && !o.executable {
            Some(format!(
                "{name} is in the mask ROM ({}), which no store changes: `ro` only",
                o.section
            ))
        } else {
            return Err(format!(
                "object {name} [{lo:#x}, {hi:#x}) of the ROM image ({}) is neither in the ROM's data [{:#x}, {:#x}) nor in the mask ROM [{:#x}, {:#x}) outside its code; only those are named by `global` (docs/isa/trust.md, \"Global variables\")",
                o.section, DATA.start, DATA.end, MASK.start, MASK.end
            ));
        };
        Ok(GlobalObj {
            addr: o.addr,
            size: o.size,
            ro_only,
        })
    }

    /// The addresses of [`NORETURN`] in this image.
    pub fn noreturn(&self) -> Vec<u32> {
        NORETURN
            .iter()
            .filter_map(|n| nocompiler_rv::rv32_elf::symbol_addr(&self.bytes, n).ok())
            .collect()
    }
}

/// The object a firmware function's `global name` line names (unit U17b): the firmware's, when the
/// firmware has an `STT_OBJECT` of that name in a section (as a function's name is the firmware's
/// when it has one, `mod.rs` `read_function`), refused or not; otherwise, with `rom`, the ROM
/// image's ([`Rom::global`]), provided every other defined symbol of the firmware of that name (an
/// absolute symbol of ESP-IDF's ROM linker scripts) is at its address. `firmware` is
/// `rv32_elf::object` on the firmware and `defined` its `rv32_elf::defined_symbols` of `name`.
pub fn firmware_global(
    name: &str,
    firmware: impl FnOnce() -> Result<GlobalObj, String>,
    defined: &[nocompiler_rv::rv32_elf::Defined],
    rom: Option<&Rom>,
) -> Result<GlobalObj, String> {
    if defined.iter().any(|d| d.object_in_section) {
        return firmware();
    }
    let in_rom = |a: u64| {
        let a = a as u32;
        DATA.contains(&a) || MASK.contains(&a)
    };
    let Some(r) = rom else {
        let e = match firmware() {
            Ok(g) => return Ok(g),
            Err(e) => e,
        };
        return Err(match defined.iter().find(|d| in_rom(d.addr)) {
            Some(d) => format!(
                "{e}; it is at {:#010x}, in the ROM's memory: give the ROM image, `--rom {FILE}`",
                d.addr
            ),
            None => e,
        });
    };
    let g = r.global(name).map_err(|e| match defined {
        [] => format!(
            "no symbol named {name} in the image; in the ROM image {}: {e}",
            r.path
        ),
        _ => format!(
            "the image's symbol {name} is not a data object; in the ROM image {}: {e}",
            r.path
        ),
    })?;
    if let Some(d) = defined.iter().find(|d| d.addr != u64::from(g.addr)) {
        return Err(format!(
            "the name is ambiguous: the image's symbol {name} is at {:#010x}, the ROM image's object {name} at {:#010x}",
            d.addr, g.addr
        ));
    }
    Ok(g)
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// What a result that uses ROM bytes says of them: `rom esp32c61_rev100_rom.elf sha256 …`.
pub fn note() -> String {
    format!("rom {FILE} sha256 {SHA256}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use nocompiler_rv::rv32_elf::Defined;

    fn rom() -> Rom {
        let p = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/rv32/fixtures/esp32c61_rev100_rom.elf"
        );
        Rom::read(p).unwrap()
    }

    #[test]
    fn the_heap_end_is_the_rom_layouts() {
        let r = rom();
        let a = nocompiler_rv::rv32_elf::symbol_addr(&r.bytes, "_dram0_rtos_reserved_start");
        assert_eq!(a, Ok(HEAP_END));
    }

    fn alias(addr: u64) -> Defined {
        Defined {
            addr,
            object_in_section: false,
        }
    }

    #[test]
    fn a_firmware_name_resolves_to_one_object() {
        let r = rom();
        let fw = |addr| {
            move || {
                Ok(GlobalObj {
                    addr,
                    size: 4,
                    ro_only: None,
                })
            }
        };
        let none = || Err::<GlobalObj, String>("no symbol named s_ticks_per_us".into());
        // the firmware's object wins, as a function's name does
        let own = [Defined {
            addr: 0x4080_9000,
            object_in_section: true,
        }];
        let g = firmware_global("s_ticks_per_us", fw(0x4080_9000), &own, Some(&r)).unwrap();
        assert_eq!(g.addr, 0x4080_9000);
        // no symbol in the firmware, or an alias at the ROM object's address: the ROM's
        for d in [&[][..], &[alias(0x4084_fb8c)][..]] {
            let g = firmware_global("s_ticks_per_us", none, d, Some(&r)).unwrap();
            assert_eq!((g.addr, g.size, g.ro_only), (0x4084_fb8c, 4, None));
        }
        // an alias elsewhere: two meanings
        let e =
            firmware_global("s_ticks_per_us", none, &[alias(0x4080_0000)], Some(&r)).unwrap_err();
        assert!(e.contains("ambiguous") && e.contains("0x4084fb8c"), "{e}");
        // without the ROM image, an alias into the ROM's memory says to give it
        let e = firmware_global("s_ticks_per_us", none, &[alias(0x4084_fb8c)], None).unwrap_err();
        assert!(e.contains("--rom esp32c61_rev100_rom.elf"), "{e}");
        let e = firmware_global("s_ticks_per_us", none, &[], None).unwrap_err();
        assert_eq!(e, "no symbol named s_ticks_per_us");
    }

    #[test]
    fn the_address_decides_what_a_rom_object_may_be() {
        let r = rom();
        let g = r.global("s_ticks_per_us").unwrap();
        assert_eq!(
            g.ro_only, None,
            "a `.data_*` object (W, not A), reserved side"
        );
        let g = r.global("g_offset_of_active_bootloader").unwrap();
        assert!(
            g.ro_only.unwrap().contains("heap"),
            "`.bss_ets` (WA), heap side"
        );
        let g = r.global("__clz_tab").unwrap();
        assert_eq!((g.addr, g.size), (0x4003_b140, 256));
        assert!(g.ro_only.unwrap().contains("mask ROM"));
        let g = r.global("crc16_le_table_ptr").unwrap();
        assert!(
            g.ro_only.unwrap().contains("(.rodata.interface)"),
            "W in the mask ROM"
        );
        let e = r.global("g_shared_buffers").unwrap_err();
        assert!(e.contains("is neither in the ROM's data"), "{e}");
        let e = r.global("_bss_start_ets").unwrap_err();
        assert!(e.contains("not a data object"), "{e}");
    }
}
