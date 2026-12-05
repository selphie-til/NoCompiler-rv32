import NoCompiler.RV32.Sound.Main
import NoCompiler.RV32.Image
import NoCompiler.RV32.Frame
import TypedTests.RV32Check

/-
An image of two segments, far apart in memory (docs/rv32/phase5-widening-design.md, U9a): `nc_qmul`
in flash (`0x4200626e`) and `nc_pixel_index` in IRAM (`0x40801888`), the two functions of
RV32Check.lean as one `Code`.

* the image fetches in each segment (`Code.fetch`), and nowhere between them;
* `Meets` of each function, proved on the image of its own segment, holds on the image of both
  (`Meets.of_seg`, from the image-agreement lemma `Meets.congr_fetch`), with nothing re-checked;
* `Protected` and `Loaded` are about each segment, not about the span between them: a region
  that lies between the two segments may be written, and a region that overlaps either
  segment may not.
-/
namespace TypedTests.RV32Image

open NoCompiler.RV32 TypedTests.RV32Check

/-! ## Fetch -/

def twoCode : Code := ⟨qmulCode.segs ++ pixelCode.segs⟩

example : twoCode.fetch 0x4200626e = some ⟨.rop .mul a5 a0 a1, 4⟩ := by decide
example : twoCode.fetch 0x4200627c = some ⟨.jalr 0 1 0, 2⟩ := by decide
example : twoCode.fetch 0x40801888 = some ⟨.iop .sltiu a5 a0 5, 4⟩ := by decide
example : twoCode.fetch 0x408018a0 = some ⟨.jalr 0 1 0, 2⟩ := by decide
/-- Between the segments, and past the end of each, there is no instruction. -/
example : twoCode.fetch 0x40a00000 = none := by decide
example : twoCode.fetch 0x4200627e = none := by decide
example : twoCode.fetch 0x408018a2 = none := by decide
/-- The last parcel of a segment is not the first half of an instruction that goes on in another. -/
example : (Code.single 0x42000000 #[0x0003]).fetch 0x42000000 = none := by decide
example : (Code.mk [⟨0x42000000, #[0x0003]⟩, ⟨0x42000002, #[0x0000]⟩]).fetch 0x42000000 = none := by
  decide

/-! ## `Meets` on the image of both -/

theorem qmul_meets_two (T : TokEnv) : Meets twoCode [(0x4200626e, 16)] 0x4200626e T sig := by
  refine Meets.of_seg ?_ ?_ (qmul_meets T)
  · simp [twoCode, qmulCode, Code.single]
  · intro g' hg' hne pc hpc hm
    simp only [twoCode, qmulCode, pixelCode, Code.single, List.mem_append,
      List.mem_singleton] at hg'
    rcases hg' with rfl | rfl
    · exact hne rfl
    · simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hpc
      change (pc - 0x40801888).toNat < 2 * 13 at hm
      bv_omega

theorem pixel_meets_two (T : TokEnv) : Meets twoCode [(0x40801888, 26)] 0x40801888 T sig := by
  refine Meets.of_seg ?_ ?_ (pixel_meets T)
  · simp [twoCode, qmulCode, pixelCode, Code.single]
  · intro g' hg' hne pc hpc hm
    simp only [twoCode, qmulCode, pixelCode, Code.single, List.mem_append,
      List.mem_singleton] at hg'
    rcases hg' with rfl | rfl
    · simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hpc
      change (pc - 0x4200626e).toNat < 2 * 8 at hm
      bv_omega
    · exact hne rfl

#print axioms qmul_meets_two
#print axioms pixel_meets_two

/-! ## `Protected` and `Loaded` are per segment -/

/-- A permission that lets a run write 64 bytes between the two segments (0x40a00000, past the
    IRAM segment and before the flash one), and has no stack. -/
def gapPerm : Perm := { rd := [], wr := [⟨0x40a00000, 64⟩], stk := ⟨0x40a00100, 0⟩ }

/-- Writable memory between the segments is not code, nor is the peripheral window. An image of one span from the IRAM segment
    to the flash one would contain it. -/
theorem gap_protected : Protected twoCode gapPerm := by
  rintro x hx ⟨g, hg, hm⟩
  simp only [twoCode, qmulCode, pixelCode, Code.single, List.mem_append,
    List.mem_singleton] at hg
  unfold Perm.writable Perm.shMem at hx
  simp only [gapPerm, List.mem_singleton, exists_eq_left, Region.mem, List.not_mem_nil, false_and,
    exists_false, or_false] at hx
  rcases hg with rfl | rfl <;> rcases hx with hx | hx | hx
  · change (x - 0x4200626e).toNat < 2 * 8 at hm; bv_omega
  · change (x - 0x4200626e).toNat < 2 * 8 at hm; change (x - 0x40a00100).toNat < 0 at hx; omega
  · change (x - 0x4200626e).toNat < 2 * 8 at hm; change (x - 0x60000000).toNat < 0xD0000 at hx
    bv_omega
  · change (x - 0x40801888).toNat < 2 * 13 at hm; bv_omega
  · change (x - 0x40801888).toNat < 2 * 13 at hm; change (x - 0x40a00100).toNat < 0 at hx; omega
  · change (x - 0x40801888).toNat < 2 * 13 at hm; change (x - 0x60000000).toNat < 0xD0000 at hx
    bv_omega

/-- A permission that lets a run write the first 4 bytes of the IRAM segment is not protected. -/
theorem iram_unprotected : ¬ Protected twoCode { gapPerm with wr := [⟨0x40801888, 4⟩] } := by
  intro h
  refine h 0x40801888 (Or.inl ⟨⟨0x40801888, 4⟩, List.mem_singleton_self _, by
    show (0x40801888 - 0x40801888 : Word).toNat < 4; decide⟩) ⟨pixelCode.segs[0], by
    simp [twoCode, pixelCode, Code.single], by
    change (0x40801888 - 0x40801888 : Word).toNat < 2 * 13; decide⟩

example : twoCode.Aligned := by decide

end TypedTests.RV32Image
