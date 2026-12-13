import Mathlib
open MeasureTheory Set
open scoped ENNReal
namespace Multiples

theorem scale_excess (A B C : Set ℝ) :
    volume ((A ∪ (((fun x : ℝ => 4*x) ⁻¹' B) ∪ ((fun x : ℝ => 3*x) ⁻¹' B))) ∪
      ((fun x : ℝ => (2/3)*x) ⁻¹' C)) ≤
      volume A + (1/4+1/3) * volume B + 3/2 * volume C := by
  apply (measure_union_le _ _).trans
  refine add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans ?_))) ?_
  · rw [Real.volume_preimage_mul_left (by norm_num : (4 : ℝ) ≠ 0),
        Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0), add_mul]
    norm_num [ENNReal.ofReal_div_of_pos, ← one_div]
  · rw [Real.volume_preimage_mul_left (by norm_num : (2/3 : ℝ) ≠ 0)]
    norm_num [ENNReal.ofReal_div_of_pos]

#print axioms scale_excess
end Multiples

