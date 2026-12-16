import Q484.Signed.CMMarkChartSigma
import Q484.Signed.CMMarkFactorialValue

namespace Q484.Signed
open PowerSeries Q484.HeightGrid

variable {F K : Type} [NormedField F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base : ℕ} {E : WeierstrassCurve F} {v : PowerSeries F}

theorem cm_mark_chart_value (d : SigmaFormalChart E v)
    (h₂ : IsIntegral ℤ ((base : F) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : F) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : F) * E.a₆)) :
    ∃ P : PowerSeries F, P * bernardiSeries v = d.t ∧ constantCoeff P = 1 ∧
      CMFactorial (base^4) 6 P ∧ CMFactorial (base^4) 6 P⁻¹ ∧
      ∀ (σ : F →+* K) (R : ℝ) (z : K), 0 ≤ R →
        R * (p : ℝ)^6 ≤ ‖((base^4 : ℕ) : K)‖ → ‖z‖ ≤ R*(1/2) →
        let val := fun Q => hValue (PowerSeries.map σ Q) z
        val P * val (bernardiSeries v) = val d.t ∧
          val (P⁻¹) * val d.t = val (bernardiSeries v) := by
  obtain ⟨P,hP,h0,hf,hi⟩ := cm_mark_chart_sigma d h₂ h₄ h₆
  have ht : CMFactorial (base^4) 6 d.t :=
    (cm_mark_chart_integral d h₂ h₄ h₆).1.mono (dvd_pow_self base (by decide)) (by decide)
  have he : P⁻¹ * d.t = bernardiSeries v := by
    rw [← hP, ← mul_assoc, PowerSeries.inv_mul_cancel P (h0.trans_ne one_ne_zero), one_mul]
  have hs : CMFactorial (base^4) 6 (bernardiSeries v) := he ▸ hi.mul ht
  refine ⟨P,hP,h0,hf,hi,?_⟩
  intro σ R z hr hR hz val
  unfold val
  rw [← CMFactorial.value_mul p σ hf hs hr hR hz,
    ← CMFactorial.value_mul p σ hi ht hr hR hz, hP, he]
  exact ⟨rfl,rfl⟩

end Q484.Signed
