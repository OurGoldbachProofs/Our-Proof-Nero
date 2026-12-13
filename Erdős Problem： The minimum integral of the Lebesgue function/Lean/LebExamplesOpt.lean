import Mathlib
open Real MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Leb.Examples

def bestNode : ℝ := ((8:ℝ)/9) ^ ((1:ℝ)/3)

theorem bestNode_pos : 0 < bestNode := Real.rpow_pos_of_pos (by norm_num) _

theorem bestNode_le_one : bestNode ≤ 1 :=
  Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

theorem bestNode_cube : bestNode^3 = (8:ℝ)/9 := by
  simpa [bestNode, one_div] using
    (Real.rpow_inv_natCast_pow (x := (8:ℝ)/9) (by norm_num) (n := 3) (by decide))

theorem bestNode_ne_chebyshev : bestNode ≠ Real.sqrt 3 / 2 := by
  intro h
  have hc := bestNode_cube
  rw [h, div_pow, show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by
      rw [pow_succ,Real.sq_sqrt (by norm_num)]] at hc
  have hu : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff.mpr (by norm_num))
  linarith

theorem three_difference {b : ℝ} (hb : 0 < b) :
    3*b + 4/(3*b^2) - 2 - (9/2*bestNode - 2) =
      3*(b-bestNode)^2*(2*b + bestNode)/(2*b^2) := by
  field_simp
  nlinarith only [bestNode_cube]

theorem three_value_deriv {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => 3*x + 4/(3*x^2) - 2) (3 - 8/(3*b^3)) b := by
  have h := (((hasDerivAt_id' b).pow 2).const_mul 3)
  convert (((hasDerivAt_id' b).const_mul 3).add
    ((hasDerivAt_const b (4:ℝ)).div h (by change 3*b^2 ≠ 0; positivity))).sub_const 2 using 1
  <;> norm_num <;> field_simp <;> ring

theorem three_deriv_negative {b : ℝ} (hb : 0 < b) (hlt : b < bestNode) :
    3 - 8/(3*b^3) < 0 := by
  have h : b^3 < bestNode^3 := pow_lt_pow_left₀ hlt hb.le (by decide)
  rw [bestNode_cube] at h
  rw [sub_neg, lt_div_iff₀ (by positivity)]
  linarith

theorem three_deriv_positive {b : ℝ} (hgt : bestNode < b) :
    0 < 3 - 8/(3*b^3) := by
  have hb := bestNode_pos.trans hgt
  have h : bestNode^3 < b^3 := pow_lt_pow_left₀ hgt bestNode_pos.le (by decide)
  rw [bestNode_cube] at h
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  linarith

#print axioms three_difference
#print axioms three_value_deriv
end Leb.Examples
