import Q484.Signed.CMMarkFactorialUnit
import Q484.HeightGrid.HValueUnit

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial

variable {I J F K Y : Type} [NormedField F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq Y]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {B : ℝ} {E : WeierstrassCurve F} {v : PowerSeries F}

theorem cm_mark_chart_unit (rank : Y → ℕ) (ξ : MarkIndex I J)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (d : SigmaFormalChart E v) (L : ℕ)
    (h₂ : IsIntegral ℤ ((base : F) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : F) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : F) * E.a₆))
    (hf : 6 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hr : R (.inl ξ) * (p : ℝ)^6 ≤ ‖((base^4 : ℕ) : K)‖) (hB : 0 ≤ B) :
    let val := fun Q => hValue (PowerSeries.map σ Q) (x (.inl ξ))
    let approx := fun a : K => ∃ t : K,
      CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R (base^4) N factor cut
        rank B ((1/2 : ℝ)^(L+1)) (a • (1 : Matrix Y Y K)) (t • 1)
    ∃ a b : K, a * val (bernardiSeries v) = val d.t ∧
      b * val d.t = val (bernardiSeries v) ∧ a*b = 1 ∧ approx a ∧ approx b := by
  intro val approx
  obtain ⟨P,_,h0,hp,hi,hv⟩ := cm_mark_chart_value (K := K) p d h₂ h₄ h₆
  obtain ⟨ha,hb⟩ := hv σ _ _ (hR _) hr hξ
  have hunit : val P * val (P⁻¹) = 1 := by
    unfold val
    rw [← CMFactorial.value_mul p σ hp hi (hR _) hr hξ,
      PowerSeries.mul_inv_cancel P (h0.trans_ne one_ne_zero), map_one, hValue_one]
  exact ⟨val P, val (P⁻¹), ha, hb, hunit,
    cm_mark_factorial_unit p rank ξ c σ x R P L hp hf hR hξ hr hB,
    cm_mark_factorial_unit p rank ξ c σ x R (P⁻¹) L hi hf hR hξ hr hB⟩

end Q484.Signed
