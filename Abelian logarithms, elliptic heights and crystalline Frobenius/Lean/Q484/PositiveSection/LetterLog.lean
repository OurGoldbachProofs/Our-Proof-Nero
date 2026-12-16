import Mathlib

namespace Q484.PositiveSection

theorem letterLog (D card bits : ℕ) {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    Real.log (1 + ((D : ℝ) + 1) ^ card * (Real.exp x * Real.exp δ + 2 / (2 : ℝ)^bits)) ≤
      Real.log 4 + card * (D : ℝ) + x + δ := by
  have hpow : ((D : ℝ) + 1)^card ≤ Real.exp (card * (D : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have herr : 2 / (2 : ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hprod : 1 ≤ Real.exp x * Real.exp δ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hx) (Real.one_le_exp_iff.mpr hδ)
  have hmain : 1 ≤ Real.exp (card * (D : ℝ)) * (Real.exp x * Real.exp δ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity)) hprod
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 1 + Real.exp (card * (D : ℝ)) * (3 * (Real.exp x * Real.exp δ)) := by
      exact add_le_add le_rfl (mul_le_mul hpow (by linarith) (by positivity) (by positivity))
    _ ≤ _ := by linarith

end Q484.PositiveSection
