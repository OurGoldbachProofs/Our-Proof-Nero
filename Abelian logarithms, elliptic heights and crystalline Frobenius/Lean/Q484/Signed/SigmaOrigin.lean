import Q484.Signed.SigmaBernardi

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K]

/-- On the origin chart N is a unit, with no normalization of its
constant term. Clear the logarithmic derivative by multiplying by N². -/
theorem sigma_origin_unit {N : PowerSeries K} (hn : constantCoeff N ≠ 0) :
    X ^ 2 * sigmaCurv N = (X ^ 2 * derivative (derivative N * N⁻¹)) * N ^ 2 := by
  have he : derivative (derivative N * N⁻¹) = sigmaCurv N * (N⁻¹) ^ 2 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_inv']
    unfold sigmaCurv
    linear_combination -(derivative (derivative N) * N⁻¹) * PowerSeries.mul_inv_cancel N hn
  rw [he, mul_assoc (X ^ 2) _ (N ^ 2), mul_assoc (sigmaCurv N), ← mul_pow,
    PowerSeries.inv_mul_cancel N hn, one_pow, mul_one]

/-- The pole factor contributes minus its order after clearing X². -/
theorem sigma_origin_power (m : ℕ) :
    X ^ 2 * sigmaCurv ((X : PowerSeries K) ^ m) =
      (-C (m : K)) * (X ^ m) ^ 2 := by
  have h : X ^ 2 * sigmaCurv (X : PowerSeries K) = (-1) * X ^ 2 := by
    simp [sigmaCurv]
  simpa only [map_natCast, mul_neg, mul_one] using sigmaCurv_cleared_pow h m

/-- L is X times the logarithmic derivative of N/X^m. -/
theorem sigma_origin_difference {N L : PowerSeries K} {m : ℕ}
    (hL : L = -C (m : K) + X * (derivative N * N⁻¹)) :
    X * derivative L - L =
      X ^ 2 * derivative (derivative N * N⁻¹) - (-C (m : K)) := by
  rw [hL, map_add, map_neg, derivative_C, Derivation.leibniz, derivative_X,
    smul_eq_mul, smul_eq_mul]
  ring

theorem sigma_origin_factors {N D L : PowerSeries K} {m : ℕ}
    (hn : constantCoeff N ≠ 0) (hd : D = X ^ m)
    (hL : L = -C (m : K) + X * (derivative N * N⁻¹)) :
    ∃ P Q : PowerSeries K, X ^ 2 * sigmaCurv N = P * N ^ 2 ∧
      X ^ 2 * sigmaCurv D = Q * D ^ 2 ∧ X * derivative L - L = P - Q := by
  subst D
  exact ⟨_, _, sigma_origin_unit hn, sigma_origin_power m, sigma_origin_difference hL⟩

end Q484.Signed
