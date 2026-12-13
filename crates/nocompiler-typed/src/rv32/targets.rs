//! Explicit edges for indirect calls the instruction scan did not resolve.

use super::ROM_PREFIX;
use super::ann::{Ann, AnnError};
use super::rom::Rom;
use nocompiler_rv::rv32_elf::defined_symbols;
use std::collections::BTreeMap;

pub(super) type Targets = BTreeMap<usize, Target>;

pub(super) struct Target {
    pub addr: u32,
    pub line: usize,
}

/// Resolve a symbol in the firmware first, or in ROM when it has no definition in firmware.
/// `rom:` explicitly selects the ROM image.
pub(super) fn address(text: &str, elf: &[u8], rom: Option<&Rom>) -> Result<u32, String> {
    if let Some(hex) = text.strip_prefix("0x") {
        return u32::from_str_radix(hex, 16)
            .ok()
            .filter(|_| hex.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| format!("`{text}` is not a 32-bit hexadecimal address"));
    }
    let (name, found) = if let Some(name) = text.strip_prefix(ROM_PREFIX) {
        let r = rom.ok_or("give the ROM image with `--rom`")?;
        (name, defined_symbols(&r.bytes, name)?)
    } else {
        let firmware = defined_symbols(elf, text)?;
        let found = match rom {
            Some(r) if firmware.is_empty() => defined_symbols(&r.bytes, text)?,
            _ => firmware,
        };
        (text, found)
    };
    match found.as_slice() {
        [sym] => u32::try_from(sym.addr)
            .map_err(|_| format!("`{name}` is outside the 32-bit address space")),
        [] => Err(format!("no defined symbol named `{name}`")),
        _ => Err(format!(
            "{} defined symbols are named `{name}`",
            found.len()
        )),
    }
}

pub(super) fn resolve(
    ann: &Ann,
    scanned: &BTreeMap<usize, Option<u32>>,
    elf: &[u8],
    rom: Option<&Rom>,
    stops: &[(u32, String)],
) -> Result<Targets, AnnError> {
    ann.targets.iter().map(|(&offset, target)| {
        let bad = |msg| AnnError { line: target.line, msg };
        let k = (offset / 2) as usize;
        let wrong_site = || bad(format!(
            "`target` at +{offset:#x} must name the start of an unresolved indirect call (`jalr ra` or `jalr zero` other than `ret`)"
        ));
        match scanned.get(&k).filter(|_| offset % 2 == 0) {
            Some(None) => {}
            Some(Some(addr)) => return Err(bad(format!(
                "`target` at +{offset:#x} is redundant: the instruction scan already found {addr:#010x}"
            ))),
            None => return Err(wrong_site()),
        }
        let addr = address(&target.text, elf, rom)
            .map_err(|e| bad(format!("`target {}`: {e}", target.text)))?;
        if addr % 2 != 0 {
            return Err(bad(format!("`target {}` has an odd address ({addr:#010x})", target.text)));
        }
        if let Some((_, name)) = stops.iter().find(|(a, _)| *a == addr) {
            return Err(bad(format!("`target` cannot designate the stop `{name}` ({addr:#010x})")));
        }
        Ok((k, Target { addr, line: target.line }))
    }).collect()
}
