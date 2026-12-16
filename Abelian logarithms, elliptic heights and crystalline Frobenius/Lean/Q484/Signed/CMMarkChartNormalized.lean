import Q484.Signed.CMMarkChartIntegral
import Q484.Signed.CMMarkFactorialShift
import Q484.Signed.CMMarkFactorialInverse
import Q484.Signed.CMMarkFactorialMono

namespace Q484.Signed
open PowerSeries

variable {K : Type} [NormedField K] [CharZero K] {base : ℕ}

theorem cm_mark_chart_normalized {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v)
    (h₂ : IsIntegral ℤ ((base : K) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : K) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : K) * E.a₆)) :
    (∃ U : PowerSeries K, d.t = X*U ∧ constantCoeff U = 1 ∧ CMFactorial (base^4) 4 U) ∧
      CMFactorial (base^4) 4 (X^2*v) := by
  obtain ⟨ht,hw⟩ := cm_mark_chart_integral d h₂ h₄ h₆
  have ht₁ : coeff 1 d.t = 1 := by
    have hh := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at hh
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using hh
  obtain ⟨V,hwv,hV⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w ht₁ d.equation
  let U := (1 + X^2*v)*V
  have hU : constantCoeff U = 1 := by simp [U,hV]
  have he : d.t = X*U := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K)))
    rw [← d.coordinate, hwv]
    unfold U
    ring
  have ht' : CMFactorial base 1 (X^1 * U) := by rw [pow_one, ← he]; exact ht
  have hu : CMFactorial (base^4) 4 U :=
    (ht'.shift hU).mono (pow_dvd_pow _ (by decide : 1+1 ≤ 4)) (by decide)
  rw [hwv] at hw
  have hv : CMFactorial (base^4) 4 V := hw.shift hV
  refine ⟨⟨U,he,hU,hu⟩, ?_⟩
  have e : U * V⁻¹ = 1 + X^2*v := by
    unfold U
    rw [mul_assoc, PowerSeries.mul_inv_cancel V (hV.trans_ne one_ne_zero), mul_one]
  have h := hu.mul (hv.inv hV)
  rw [e] at h
  simpa only [add_sub_cancel_left] using h.sub CMFactorial.one

end Q484.Signed
