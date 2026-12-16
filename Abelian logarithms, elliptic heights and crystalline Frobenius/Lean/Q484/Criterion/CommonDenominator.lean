import Mathlib

open NumberField

namespace Q484.Criterion

/-- Clear the denominators of a finite family by a single nonzero algebraic integer. -/
theorem common_denominator {F J : Type} [Field F] [NumberField F] [Fintype J]
    (A : J → F) :
    ∃ a : RingOfIntegers F, a ≠ 0 ∧ ∀ j, ∃ z : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F a * A j = algebraMap (RingOfIntegers F) F z := by
  classical
  suffices h : ∀ s : Finset J, ∃ a : RingOfIntegers F, a ≠ 0 ∧
      ∀ j ∈ s, ∃ z : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F a * A j = algebraMap (RingOfIntegers F) F z by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨⟨x, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors (RingOfIntegers F)) (A i)
    have hb0 : (b : RingOfIntegers F) ≠ 0 := nonZeroDivisors.ne_zero b.property
    have hi : algebraMap (RingOfIntegers F) F b.val * A i =
        algebraMap (RingOfIntegers F) F x := by
      rw [mul_comm]
      exact hb
    refine ⟨a * b.val, mul_ne_zero ha hb0, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨a * x, by rw [map_mul, mul_assoc, hi, map_mul]⟩
    · obtain ⟨z, hz⟩ := h j hj
      exact ⟨b.val * z, by rw [map_mul, mul_comm _ (algebraMap _ _ b.val),
        mul_assoc, hz, map_mul]⟩

end Q484.Criterion
