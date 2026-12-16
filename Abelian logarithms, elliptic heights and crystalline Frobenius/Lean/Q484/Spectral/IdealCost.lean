import Mathlib

namespace Q484.Spectral

open Real

/- Lines 4832–4838. The squared Cauchy difference is the square
   of the determinant of the two vectors. -/
theorem stationReturnLower (η x : ℝ) :
    (1 - x + 4 * η^2 * x) / sqrt (1 + 4 * η^2) ≤
      sqrt ((1 - x)^2 + (2 * η * x)^2) := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (2 * η * (1 - 2 * x))]

theorem stationHalfPerimeterLower {η x u γ : ℝ}
    (hx : 0 ≤ x) (hl : 1 / 2 - u ≤ x) (hr : x ≤ 1 / 2)
    (hg : γ = (sqrt (1 + 4 * η^2) - 1) / 2) :
    1 + γ - 4 * γ * u ≤
      (1 + sqrt (x^2 + (2 * η * x)^2) + sqrt ((1 - x)^2 + (2 * η * x)^2)) / 2 := by
  rw [show x^2 + (2 * η * x)^2 = x^2 * (1 + 4 * η^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx, hg]
  have hu : 0 ≤ u := by linarith
  have hd := Real.sq_sqrt (show 0 ≤ 1 + 4 * η^2 by positivity)
  have hp := stationReturnLower η x
  rw [div_le_iff₀ (by positivity)] at hp
  apply le_of_mul_le_mul_right _ (show 0 < sqrt (1 + 4 * η^2) by positivity)
  linarith only [hp, hd, congrArg (fun z : ℝ => x * z) hd,
    congrArg (fun z : ℝ => u * z) hd,
    mul_le_mul_of_nonneg_right hl (sq_nonneg η),
    mul_nonneg hu (sq_nonneg (sqrt (1 + 4 * η^2) - 1))]

end Q484.Spectral
