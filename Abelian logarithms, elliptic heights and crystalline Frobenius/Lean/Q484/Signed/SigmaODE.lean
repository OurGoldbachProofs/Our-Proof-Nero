import Mathlib

namespace Q484.Signed

open PowerSeries

variable {L : Type*} [Field L] [CharZero L]

private theorem sigma_quotient_derivative (v w : PowerSeries L)
    (hw : constantCoeff w = 1) :
    derivative (v * w⁻¹) =
      (derivative v * w - v * derivative w) * (w⁻¹) ^ 2 := by
  have hi := PowerSeries.mul_inv_cancel w (by rw [hw]; exact one_ne_zero)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_inv']
  linear_combination -(derivative v * w⁻¹) * hi

/-- The logarithmic derivative of the squared sigma quotient is linear.
The initial derivative excludes an extra constant term. -/
theorem sigma_ode_first {w : PowerSeries L} {c : L}
    (hw : constantCoeff w = 1) (hw' : constantCoeff (derivative w) = 0)
    (h : derivative (derivative w) * w - (derivative w) ^ 2 = C c * w ^ 2) :
    derivative w = C c * X * w := by
  have hn : constantCoeff w ≠ 0 := by rw [hw]; exact one_ne_zero
  have he : derivative w * w⁻¹ = C c * X := by
    apply PowerSeries.derivative.ext
    · rw [sigma_quotient_derivative _ _ hw, ← pow_two (derivative w), h,
        mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel w hn]
      simp [Derivation.leibniz, smul_eq_mul]
    · simp [hw']
  rw [← he, mul_assoc, PowerSeries.inv_mul_cancel w hn, mul_one]

/-- Uniqueness of the normalized solution, by applying the derivative
and constant coefficient criterion to the quotient. -/
theorem sigma_ode_unique {w u : PowerSeries L} {c : L}
    (hw : constantCoeff w = 1) (hw' : constantCoeff (derivative w) = 0)
    (h : derivative (derivative w) * w - (derivative w) ^ 2 = C c * w ^ 2)
    (hu : constantCoeff u = 1) (hu' : derivative u = C c * X * u) : w = u := by
  have he : w * u⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [sigma_quotient_derivative _ _ hu, sigma_ode_first hw hw' h, hu']
      rw [show derivative (1 : PowerSeries L) = 0 by
        simpa using (PowerSeries.derivative_C (1 : L))]
      ring
    · simp [hw, hu, PowerSeries.constantCoeff_inv]
  have hn : constantCoeff u ≠ 0 := by rw [hu]; exact one_ne_zero
  have eq := congrArg (fun t : PowerSeries L => t * u) he
  simpa only [mul_assoc, PowerSeries.inv_mul_cancel u hn, mul_one, one_mul] using eq

end Q484.Signed

