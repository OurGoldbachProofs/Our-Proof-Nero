import Mathlib

namespace Q484.MovingCompare

theorem orbit_direction {δ W p : ℝ} (h : δ ≤ 2 * (2:ℝ)^(-2*p)) (hw : W+2 ≤ p/4) :
    let tol := (2:ℝ)^(-(7/4:ℝ)*p) / 2
    0 ≤ tol ∧ (2:ℝ)^W*δ ≤ tol ∧ tol+tol ≤ (2:ℝ)^(-(7/4:ℝ)*p) := by
  intro tol
  refine ⟨by unfold tol; positivity,?_,by unfold tol; linarith⟩
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^W)).trans ?_
  unfold tol
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (2:ℝ)^(W + (-2*p) + 2) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Real.rpow_two]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hw])

end Q484.MovingCompare
