import Q484.Curve.SigmaChartTwist
import Q484.Curve.ModelFixedPoints
import Q484.Curve.CommonNormalized

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
variable {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ}

theorem sigmaGaloisStable (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety F) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom]
    (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p C L) :
    letI := modelAction A B e
    ∀ σ : F ≃ₐ[k] F, ∀ y ∈ logPreimage (modelInclusion A B e).range L K,
      σ • y ∈ logPreimage (modelInclusion A B e).range L K := by
  letI := modelAction A B e
  let Γ := (modelInclusion A B e).range
  obtain ⟨_,_,_,_,_,places⟩ := common_tuple_normalized main C good Γ p hd L hn
  intro σ y hy
  obtain ⟨alg,D,N,hN,ht,hz⟩ := sigmaChartTwist A B e C good p L hn σ
  letI := alg
  obtain ⟨M,hM,_⟩ := main F p K hd A n C good
  have he := (places p K hd M hM).2.2.1
  have hzero : A.trivialExtension.ambientCoord D
      (0 : A.trivialExtension.ambientPoints K) = 0 := by
    rw [← map_zero (restrictPoints A.trivialExtension.total (fieldPointArrow F K)),
      A.trivialExtension.ambientCoord_extend]
    exact hz
  let T := Matrix.toLin' ((A.trivialExtension.coordinateMatrix C
    (A.trivial_goodParameters C good) D).map (algebraMap F K))
  have hT (x : A.points) : L (σ • x) = T (M x) :=
    (ht x).trans (A.trivialExtension.normalizedLog_change C
      (A.trivial_goodParameters C good) D p hzero M hM N hN x)
  change y ∈ logPreimage Γ L K at hy
  rw [he] at hy
  change L (σ • y) ∈ Submodule.span K (L '' (Γ : Set A.points))
  rw [hT]
  have le : Submodule.span K (M '' (Γ : Set A.points)) ≤
      (Submodule.span K (L '' (Γ : Set A.points))).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz',rfl⟩
    change T (M z) ∈ Submodule.span K (L '' (Γ : Set A.points))
    rw [← hT,(modelInclusion_mem_iff A B e z).mp hz' σ]
    exact Submodule.subset_span ⟨z,hz',rfl⟩
  exact le hy

end Q484.Curve
