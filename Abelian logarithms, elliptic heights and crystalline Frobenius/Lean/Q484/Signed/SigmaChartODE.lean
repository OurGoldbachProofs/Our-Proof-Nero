import Mathlib

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

/-- Differentiation in the logarithm parameter on the chart [t : -1 : w]. -/
theorem sigma_chart_derivative_w (E : WeierstrassCurve K) (t w : PowerSeries K)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (h : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3)
    (hd : derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2) :
    derivative w = 3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2 := by
  have hn : derivative t ≠ 0 := by
    intro hz
    have hc : constantCoeff (derivative t) = 1 := by simp [hd, ht, hw]
    simp [hz] at hc
  apply mul_left_cancel₀ hn
  have he := congrArg (fun s : PowerSeries K => derivative s) h
  simp only [pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz,
    smul_eq_mul, derivative_C] at he
  linear_combination he + derivative w * hd

/-- The chart denominator has a cubic zero with leading coefficient one. -/
theorem sigma_chart_cubic (E : WeierstrassCurve K) (t w : PowerSeries K)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (ht1 : coeff 1 t = 1)
    (h : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3) :
    ∃ u : PowerSeries K, w = X ^ 3 * u ∧ constantCoeff u = 1 := by
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr ht
  have hv0 : constantCoeff v = 1 := by
    rw [hv, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at ht1
    exact ht1
  let d := 1 - C E.a₂ * t ^ 2 - C E.a₄ * t * w - C E.a₆ * w ^ 2
  have hd : constantCoeff d = 1 := by simp [d, ht, hw]
  have he : w * d = t ^ 3 := by
    unfold d
    linear_combination h
  refine ⟨v ^ 3 * d⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_pow, ← hv, ← he, mul_assoc,
      PowerSeries.mul_inv_cancel d (by rw [hd]; exact one_ne_zero), mul_one]
  · simp [PowerSeries.constantCoeff_inv, hd, hv0]

end Q484.Signed
