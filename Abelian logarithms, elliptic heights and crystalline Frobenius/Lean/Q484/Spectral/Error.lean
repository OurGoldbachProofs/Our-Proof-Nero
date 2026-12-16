import Mathlib

namespace Q484.Spectral

/- Q484_Heights_Frobenius.tex, lines 4910–4916. The ratio estimate
comes from the rounding step. The logarithm in the paper has base two. -/
theorem alpha_le (r ε : ℝ) (hr : 0 ≤ r) (he : r ≤ ε) :
    Real.log (1 + 3 * r) / Real.log 2 ≤ (3 / Real.log 2) * ε := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * r by positivity)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

theorem alpha_norm_le {E : Type*} [NormedAddCommGroup E] (Y Z G : E)
    (U : ℝ) (hY : Y ≠ 0)
    (hround : ‖Y - Z - G‖ ≤ (2 : ℝ) ^ (-(U ^ (350 : ℕ))) * ‖Y‖) :
    Real.log (1 + 3 * (‖Y - Z - G‖ / ‖Y‖)) / Real.log 2 ≤
      (3 / Real.log 2) * (2 : ℝ) ^ (-(U ^ (350 : ℕ))) :=
  alpha_le _ _ (div_nonneg (norm_nonneg _) (norm_nonneg _))
    ((div_le_iff₀ (norm_pos_iff.mpr hY)).mpr hround)

-- Dhalf stands for D raised to a/2.
theorem beta_le (m q Dhalf : ℝ) (hm : 0 < m) (hD : 0 < Dhalf)
    (hq : m * Dhalf ≤ q) : m / (m + q) ≤ Dhalf⁻¹ := by
  have hqpos : 0 < q := lt_of_lt_of_le (mul_pos hm hD) hq
  rw [← one_div, div_le_div_iff₀ (add_pos hm hqpos) hD, one_mul]
  exact hq.trans (le_add_of_nonneg_left hm.le)

end Q484.Spectral
