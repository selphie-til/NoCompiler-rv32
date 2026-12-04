//! The screen an assumed callee's bytes pass before its contract may be assumed (unit U9c).
//!
//! `safe prove ... --assume SYM=FILE.ann` makes the theorem say: if `SYM`, run on its own bytes,
//! meets the signature in `FILE.ann`, then the proved functions meet theirs. Nothing here checks
//! that contract; the screen only looks for two ways the hypothesis would visibly be false, and
//! refuses the callee when it finds one, so that a proof is not built on a hypothesis that no
//! machine state satisfies. It is a Rust heuristic over the callee's disassembly. It is not a
//! proof, and a callee that passes may still touch a peripheral through a pointer, run forever in
//! a loop, or break its signature in any other way.
//!
//! What it checks, on the instructions of the symbol's range (`size` bytes from the entry):
//!
//! 1. every parcel decodes to an RV32IMC instruction the model has (a literal pool, data, an
//!    unsupported instruction or a CSR access ends the screen);
//! 2. no `lui` or `auipc` makes a constant in the peripheral window
//!    [`PERIPHERAL`] (`0x60000000..0x80000000`): the model has no step for a peripheral register,
//!    so a callee that reads or writes one has a contract that is false in the model;
//! 3. no call (`jal ra`, `jalr ra`), no other `jal`/`jalr` with a link register and no jump
//!    through a register except `ret` (`jalr x0, 0(ra)`): the contract is stated on the callee's
//!    own region, and a call or a tail call leaves it;
//! 4. every branch and jump lands on an instruction inside the range, and control cannot fall
//!    off the end;
//! 5. a `ret` is reachable from the entry, and from every instruction reachable from the entry
//!    some `ret` is reachable (so there is no path into a loop that cannot exit, a trap or `j .`).
//!
//! Item 5 is a graph property of the instructions. A loop with an exit passes it whether or not
//! it terminates, so "always returns" is not established.

use super::check::{Dom, fetch, target_of};
use nocompiler_rv::rv32::Instr;
use nocompiler_rv::rv32_elf::Code;
use std::ops::Range;

/// The addresses taken to be peripheral registers: the ESP32-C61's peripherals end at
/// `0x600CFFFF` (TRM table 5.3-1, `docs/rv32/phase0.md`), and nothing else is mapped between
/// `0x60000000` and `0x80000000`.
pub const PERIPHERAL: Range<u32> = 0x6000_0000..0x8000_0000;

/// What the screen checks, for the message of a refusal and the documentation.
pub const WHAT: &str = "every parcel decodes; no lui/auipc builds an address in 0x60000000..0x7fffffff (peripheral registers); no call, tail call or jump through a register (only `ret`); every branch and jump lands inside the symbol and control cannot run off its end; a `ret` is reachable and from every reachable instruction a `ret` is reachable. It is a heuristic over the disassembly, not a proof";

/// The region the assumed contract is about: the symbol's own bytes.
pub fn dom(code: &Code) -> Dom {
    vec![(code.base, 2 * code.halves.len() as u64)]
}

/// `Ok` when the callee passes the screen; `Err` says which instruction fails which item.
pub fn screen(code: &Code) -> Result<(), String> {
    let size = code.halves.len();
    let entry = code.base;
    let at = |k: usize| format!("{:#010x} (+{:#x})", entry.wrapping_add(2 * k as u32), 2 * k);
    // the instructions, in order
    let mut insns = Vec::new();
    let mut k = 0;
    while k < size {
        match fetch(code, k) {
            Some(d) if k + usize::from(d.len) / 2 <= size => {
                insns.push((k, d));
                k += usize::from(d.len) / 2;
            }
            _ => {
                return Err(format!(
                    "the bytes at {} do not decode to an RV32IMC instruction inside the symbol (a literal pool, data, or an instruction the model lacks); the screen cannot see what the function does",
                    at(k)
                ));
            }
        }
    }
    if insns.is_empty() {
        return Err("the symbol has no bytes".into());
    }
    let index_of = |k: usize| insns.iter().position(|(j, _)| *j == k);
    // successors, as indices into `insns`; `None` is a `ret`
    let mut succs: Vec<Vec<usize>> = Vec::new();
    let mut rets: Vec<usize> = Vec::new();
    for (n, (k, d)) in insns.iter().enumerate() {
        let next = (n + 1 < insns.len()).then_some(n + 1);
        let fall = |why: &str| {
            next.ok_or_else(|| {
                format!(
                    "control runs off the end of the symbol after {} ({why})",
                    at(*k)
                )
            })
        };
        let jump_to = |off: i32, what: &str| {
            target_of(entry, size, *k, off)
                .and_then(index_of)
                .ok_or_else(|| {
                    format!(
                        "the {what} at {} goes outside the symbol (or into the middle of an instruction); a contract on the callee's own bytes cannot cover where it goes",
                        at(*k)
                    )
                })
        };
        let s = match d.instr {
            Instr::Lui(_, imm) => {
                let c = (imm.value & 0xf_ffff) << 12;
                if PERIPHERAL.contains(&c) {
                    return Err(format!(
                        "`lui` at {} builds {c:#010x}, in the peripheral registers' window ({:#010x}..{:#010x}): the model has no step for a peripheral access, so its contract could not hold",
                        at(*k),
                        PERIPHERAL.start,
                        PERIPHERAL.end
                    ));
                }
                vec![fall("a `lui`")?]
            }
            Instr::Auipc(_, imm) => {
                let c = entry
                    .wrapping_add(2 * *k as u32)
                    .wrapping_add((imm.value & 0xf_ffff) << 12);
                if PERIPHERAL.contains(&c) {
                    return Err(format!(
                        "`auipc` at {} builds an address near {c:#010x}, in the peripheral registers' window: the model has no step for a peripheral access, so its contract could not hold",
                        at(*k)
                    ));
                }
                vec![fall("an `auipc`")?]
            }
            Instr::Jal(rd, off) if rd.0 == 0 => vec![jump_to(off.signed(), "jump")?],
            Instr::Jal(rd, _) => {
                return Err(format!(
                    "the `jal` at {} writes {}: it is a call; the contract is stated on the callee's own region, which a call leaves",
                    at(*k),
                    if rd.0 == 1 { "ra" } else { "a link register" }
                ));
            }
            Instr::Jalr(rd, rs1, off) if rd.0 == 0 && rs1.0 == 1 && off.signed() == 0 => {
                rets.push(n);
                vec![]
            }
            Instr::Jalr(..) => {
                return Err(format!(
                    "the `jalr` at {} is a call or a jump through a register (only `ret` is allowed); it leaves the callee's own region",
                    at(*k)
                ));
            }
            Instr::Branch(_, _, _, off) => {
                vec![jump_to(off.signed(), "branch")?, fall("a branch")?]
            }
            _ => vec![fall("an instruction")?],
        };
        succs.push(s);
    }
    if rets.is_empty() {
        return Err("no `ret` (jalr x0, 0(ra)) in the symbol: it has no return path".into());
    }
    // reachable from the entry
    let mut reach = vec![false; insns.len()];
    let mut stack = vec![0usize];
    while let Some(n) = stack.pop() {
        if !std::mem::replace(&mut reach[n], true) {
            stack.extend(&succs[n]);
        }
    }
    if !rets.iter().any(|r| reach[*r]) {
        return Err("no `ret` is reachable from the entry: the function has no return path".into());
    }
    // from which instructions a `ret` is reachable
    let mut preds: Vec<Vec<usize>> = vec![vec![]; insns.len()];
    for (n, ss) in succs.iter().enumerate() {
        for s in ss {
            preds[*s].push(n);
        }
    }
    let mut back = vec![false; insns.len()];
    let mut stack: Vec<usize> = rets.clone();
    while let Some(n) = stack.pop() {
        if !std::mem::replace(&mut back[n], true) {
            stack.extend(&preds[n]);
        }
    }
    if let Some(n) = (0..insns.len()).find(|n| reach[*n] && !back[*n]) {
        return Err(format!(
            "the instruction at {} can be reached from the entry, but no `ret` can be reached from it (an infinite loop or a dead end): the function may never return",
            at(insns[n].0)
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(halves: &[u16]) -> Code {
        Code {
            base: 0x4080_0000,
            halves: halves.to_vec(),
        }
    }

    const RET: u16 = 0x8082;
    const LI_A0_1: u16 = 0x4505;
    const BEQZ_A0_4: u16 = 0xc111;
    const J_SELF: u16 = 0xa001;

    #[test]
    fn a_leaf_with_a_return_on_every_path_passes() {
        assert_eq!(screen(&code(&[LI_A0_1, RET])), Ok(()));
        // a branch over one instruction, both ways reach the `ret`
        assert_eq!(screen(&code(&[BEQZ_A0_4, LI_A0_1, RET])), Ok(()));
    }

    #[test]
    fn a_peripheral_address_is_refused() {
        // lui a5, 0x60096; ret
        let e = screen(&code(&[0x67b7, 0x6009, RET])).unwrap_err();
        assert!(e.contains("peripheral") && e.contains("0x60096000"), "{e}");
        // lui a5, 0x42000 (flash) is not
        assert_eq!(screen(&code(&[0x67b7, 0x4200, RET])), Ok(()));
    }

    #[test]
    fn no_return_path_is_refused() {
        let e = screen(&code(&[J_SELF])).unwrap_err();
        assert!(e.contains("no `ret`"), "{e}");
        // a branch whose fall-through is a loop with no exit
        let e = screen(&code(&[BEQZ_A0_4, J_SELF, RET])).unwrap_err();
        assert!(e.contains("may never return"), "{e}");
    }

    #[test]
    fn a_call_or_a_jump_out_or_running_off_the_end_is_refused() {
        // jal ra, 0 (a call to itself); ret
        let e = screen(&code(&[0x00ef, 0x0000, RET])).unwrap_err();
        assert!(e.contains("it is a call"), "{e}");
        // c.j +8, out of a 2-parcel symbol
        let e = screen(&code(&[0xa021, RET])).unwrap_err();
        assert!(e.contains("outside the symbol"), "{e}");
        let e = screen(&code(&[LI_A0_1])).unwrap_err();
        assert!(e.contains("runs off the end"), "{e}");
        // jalr x0, 0(a5): a jump through a register
        let e = screen(&code(&[0x8782, RET])).unwrap_err();
        assert!(e.contains("through a register"), "{e}");
    }

    #[test]
    fn undecodable_bytes_are_refused() {
        let e = screen(&code(&[0x0000, RET])).unwrap_err();
        assert!(e.contains("do not decode"), "{e}");
    }
}
