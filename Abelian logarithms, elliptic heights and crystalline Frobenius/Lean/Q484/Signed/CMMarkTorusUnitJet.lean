import Q484.Signed.CMMarkUnitJet
import Q484.Signed.CMMarkScalarJet
import Q484.Signed.CMMarkTorusAnalytic

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K Y : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq Y]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {B : ℝ}

theorem cm_mark_torus_unit_jet (rank : Y → ℕ) (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) ≤ 1) (hB : 0 ≤ B) :
    ∃ t : K, CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      rank B ((1/2 : ℝ)^(L+1))
      (NormedSpace.exp (σ w * x (.inl ξ)) • (1 : Matrix Y Y K)) (t • 1) := by
  obtain ⟨hM,ha,ht,he⟩ := cm_mark_torus_unit_analytic (base := base) (cut := cut)
    p ξ c σ x R w L hw hf hR hξ hw'
  obtain ⟨hm,hd⟩ := cm_mark_scalar_jet rank hM ha ht he hB
  exact ⟨_, CMUnitJet.of_zero_one hm hd⟩

theorem cm_mark_torus_pair_jet (rank : Y → ℕ) (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) * R (.inl η) ≤ 1) (hB : 0 ≤ B) :
    ∃ t : K, CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      rank B ((1/2 : ℝ)^(L+1))
      (NormedSpace.exp (σ w * x (.inl ξ) * x (.inl η)) • (1 : Matrix Y Y K)) (t • 1) := by
  obtain ⟨hM,ha,ht,he⟩ := cm_mark_torus_pair_analytic (base := base) (cut := cut)
    p ξ η c σ x R w L hw hf hR hξ hη hw'
  obtain ⟨hm,hd⟩ := cm_mark_scalar_jet rank hM ha ht he hB
  exact ⟨_, CMUnitJet.of_zero_one hm hd⟩

end Q484.Signed
