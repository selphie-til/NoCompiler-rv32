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

use sha2::{Digest, Sha256};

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

/// The `--rom` image: its bytes, and where it came from.
pub struct Rom {
    pub path: String,
    pub bytes: Vec<u8>,
}

impl Rom {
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

    /// The addresses of [`NORETURN`] in this image.
    pub fn noreturn(&self) -> Vec<u32> {
        NORETURN
            .iter()
            .filter_map(|n| nocompiler_rv::rv32_elf::symbol_addr(&self.bytes, n).ok())
            .collect()
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// What a result that uses ROM bytes says of them: `rom esp32c61_rev100_rom.elf sha256 …`.
pub fn note() -> String {
    format!("rom {FILE} sha256 {SHA256}")
}
