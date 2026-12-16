import Q484.Signed.CMMarkChartNormalized
import Q484.Signed.CMMarkFactorialExp
import Q484.Signed.CMMarkFactorialLog
import Q484.Signed.SigmaBernardiSeries

namespace Q484.Signed
open PowerSeries

variable {K : Type} [NormedField K] [CharZero K] {base : ℕ}

theorem cm_mark_chart_sigma {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v)
    (h₂ : IsIntegral ℤ ((base : K) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : K) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : K) * E.a₆)) :
    ∃ P : PowerSeries K, P * bernardiSeries v = d.t ∧ constantCoeff P = 1 ∧
      CMFactorial (base^4) 6 P ∧ CMFactorial (base^4) 6 P⁻¹ := by
  obtain ⟨⟨U,ht,hU,hu⟩,hv⟩ := cm_mark_chart_normalized d h₂ h₄ h₆
  let L := bernardiPrimitive (bernardiPrimitive (-v))
  have h0 : constantCoeff L = 0 := bernardiPrimitive_zero _
  have h₁ : constantCoeff (derivative L) = 0 := by simp [L]
  have hn : CMFactorial (base^4) 4 (X^2 * (-v)) := by rw [mul_neg]; exact hv.neg
  have hL : CMFactorial (base^4) 5 L := hn.log h0 h₁ (by simp [L])
  let D := (PowerSeries.exp K).subst L
  have hD : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff, cm_mark_exp_coeff h0]
    simp
  have hd : CMFactorial (base^4) 6 D := hL.exp h0
  have hP : CMFactorial (base^4) 6 (U * D⁻¹) :=
    (hu.mono (dvd_refl _) (by decide : 4 ≤ 6)).mul (hd.inv hD)
  have hz : constantCoeff (U * D⁻¹) = 1 := by
    rw [map_mul, hU, PowerSeries.constantCoeff_inv, hD, inv_one, one_mul]
  refine ⟨U * D⁻¹, ?_, hz, hP, hP.inv hz⟩
  change U * D⁻¹ * (X*D) = d.t
  rw [ht, show U * D⁻¹ * (X*D) = X*U * (D⁻¹*D) by ring,
    PowerSeries.inv_mul_cancel D (hD.trans_ne one_ne_zero), mul_one]

end Q484.Signed
