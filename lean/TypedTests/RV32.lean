import NoCompiler.RV32.Run
import NoCompiler.RV32.Image

/-
Tests of the RV32 machine model (NoCompiler/RV32).

The `example`s are checked by the kernel. The `#guard`s run the model with the
interpreter on code clang produced; they test the definitions and prove nothing.
Encodings are llvm-mc's.
-/
namespace NoCompiler.RV32.Tests

/-! ## Decoding -/

-- the all-zero parcel, C.EBREAK, ECALL, FENCE, a CSR read, AMOADD.W, CM.PUSH,
-- Zcb's C.ZEXT.B and Zba's SH1ADD are outside the profile
example : decodeAt 0x0000 none = none := by decide
example : decodeAt 0x9002 none = none := by decide
example : decode 0x00000073 = none := by decide
example : decode 0x0ff0000f = none := by decide
example : decode 0x30002573 = none := by decide
example : decode 0x00b6252f = none := by decide
example : decodeAt 0xb842 none = none := by decide
example : decodeAt 0x9d61 none = none := by decide
example : decode 0x20c5a533 = none := by decide
-- a 32-bit instruction cut off at the end of the code; a 48-bit encoding
example : decodeAt 0x0513 none = none := by decide
example : decodeAt 0x001f (some 0) = none := by decide

-- C.ADDI16SP sp, -64
example : decodeAt 0x7139 none = some ⟨.iop .addi 2 2 (-64), 2⟩ := by decide

/-! ## The link value is the address of the next instruction -/

def s0 : State := { regs := fun r => if r = 10 then 0x2000 else 0, pc := 0x1000, mem := fun _ => 0 }

def after (lo : Half) (hi : Option Half) : Option (Word × Word) :=
  (decodeAt lo hi).bind fun d => (exec d.instr d.len s0).map fun s => (s.pc, s.reg 1)

-- C.JAL 16 and C.JALR a0 link pc + 2
example : after 0x2801 none = some (0x1010, 0x1002) := by decide
example : after 0x9502 none = some (0x2000, 0x1002) := by decide
-- JALR ra, 0x22(ra), 32 bits, links pc + 4 and takes its target from the old ra (0)
example : after 0x80e7 (some 0x0220) = some (0x22, 0x1004) := by decide

/-! ## Arithmetic at the edges -/

example : evalR .div 0x80000000 0xffffffff = 0x80000000 := by decide
example : evalR .rem 0x80000000 0xffffffff = 0 := by decide
example : evalR .div 7 0 = 0xffffffff := by decide
example : evalR .remu 7 0 = 7 := by decide
#guard evalR .mulh 0xffffffff 0xffffffff = 0
#guard evalR .mulhu 0xffffffff 0xffffffff = 0xfffffffe
#guard evalR .mulhsu 0xffffffff 0xffffffff = 0xffffffff

/-! ## Code from clang

`clang --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -O1 -mno-relax` on

    int sum(const int *p, unsigned n) { int s = 0; for (...i < n...) s += p[i]; return s; }
    static int scale(int x) { return (int)(((long long)x * 0x30000) >> 16); }  // not inlined
    int twice(int x) { return scale(x) + scale(x + 1); }

`sum` is at offset 0 and `twice` at 0x1a of the `.text` bytes. -/

def text : Array Half := #[
  0xc999, 0x862a, 0x4501, 0x058a, 0x95b2, 0x4214, 0x0611, 0x9536, 0x1de3, 0xfeb6, 0x8082, 0x4501,
  0x8082, 0x1141, 0xc606, 0xc422, 0xc226, 0x842a, 0x0097, 0x0000, 0x80e7, 0x0220, 0x84aa, 0x0513,
  0x0014, 0x0097, 0x0000, 0x80e7, 0x0140, 0x9526, 0x40b2, 0x4422, 0x4492, 0x0141, 0x8082, 0x1593,
  0x0015, 0x952e, 0x8082]

def base : Word := 0x42000000
def stackTop : Word := 0x40820000
def array : Word := 0x40810000
def sentinel : Word := 0x100

def values : List Nat := [1, 2, 3, 4, 0xffffffff]

def image : Word → Byte := fun a =>
  let off := (a - base).toNat
  if off < 2 * text.size then BitVec.ofNat 8 (text[off / 2]!.toNat / 256 ^ (off % 2))
  else
    let k := (a - array).toNat
    if k < 4 * values.length then BitVec.ofNat 8 (values[k / 4]! / 256 ^ (k % 4)) else 0

/-- Enter at offset `at_` with `a0`, `a1`; callee-saved registers hold marks. -/
def call (at_ : Nat) (a0 a1 : Word) : State :=
  run 200 {
    regs := fun r =>
      if r = 1 then sentinel else if r = 2 then stackTop else if r = 10 then a0
      else if r = 11 then a1 else if r = 8 then 0x1111 else if r = 9 then 0x2222 else 0
    pc := base + BitVec.ofNat 32 at_
    mem := image }

def returned (s : State) : Bool :=
  s.pc == sentinel && s.reg 2 == stackTop && s.reg 8 == 0x1111 && s.reg 9 == 0x2222

#guard returned (call 0 array 5) && (call 0 array 5).reg 10 == 9
#guard returned (call 0 array 0) && (call 0 array 0).reg 10 == 0
#guard returned (call 0x1a 7 0) && (call 0x1a 7 0).reg 10 == 45
#guard returned (call 0x1a 0xffffffff 0) && (call 0x1a 0xffffffff 0).reg 10 == 0xfffffffd

/-! ## The image and the executor agree -/

def code : Code := Code.single base text

example : code.fetch base = some ⟨.branch .beq 11 0 22, 2⟩ := by decide
example : code.fetch (base + 0x10) = some ⟨.branch .bne 12 11 (-6), 4⟩ := by decide
example : code.fetch (base + 1) = none := by decide
example : code.fetch (base + 78) = none := by decide

end NoCompiler.RV32.Tests
