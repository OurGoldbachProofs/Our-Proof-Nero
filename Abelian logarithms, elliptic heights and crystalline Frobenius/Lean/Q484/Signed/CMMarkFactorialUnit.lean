import Q484.Signed.CMMarkUnitJet
import Q484.Signed.CMMarkScalarJet
import Q484.Signed.CMMarkChartValue

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial

variable {I J F K Y : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq Y]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut k : ℕ} {B : ℝ}

theorem cm_mark_factorial_unit (rank : Y → ℕ) (ξ : MarkIndex I J)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (P : PowerSeries F) (L : ℕ)
    (hP : CMFactorial base k P) (hf : k ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hr : R (.inl ξ) * (p : ℝ)^k ≤ ‖(base : K)‖) (hB : 0 ≤ B) :
    ∃ t : K, CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      rank B ((1/2 : ℝ)^(L+1))
      (hValue (PowerSeries.map σ P) (x (.inl ξ)) • (1 : Matrix Y Y K)) (t • 1) := by
  obtain ⟨hM,ha,ht,he⟩ := cm_mark_factorial_analytic (N := N) (cut := cut)
    ξ c σ x R P L hP hf hR hξ (CMFactorial.receive p σ hP (hR _) hr)
  obtain ⟨hm,hd⟩ := cm_mark_scalar_jet rank hM ha ht he hB
  refine ⟨_, CMUnitJet.of_zero_one hm ?_⟩
  simpa only [hValue, PowerSeries.coeff_map] using hd

end Q484.Signed
