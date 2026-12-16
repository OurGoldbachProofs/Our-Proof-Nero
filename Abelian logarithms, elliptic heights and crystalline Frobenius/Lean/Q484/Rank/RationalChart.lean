import Q484.Rank.AbelianRank
import Q484.Rank.TensorLog
import Q484.Rank.PointBasis
import Q484.Rank.AlgebraicPower
import Q484.Rank.Milne
import Q484.Rank.Tensor
import Q484.Rank.PadicChart
import Q484.Rank.LogChart

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- §11 on the scheme of a power. The hypotheses specify the power
coordinates, the action of the endomorphism algebra and the complement
projection at the identity component. The all-places assertion is used only
at a cyclically dense point of this power. -/
theorem rational_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {D ρ : Type} [DivisionRing D] [Algebra ℚ D] [CharZero D]
    [Fintype ρ]
    [Module D (TensorProduct ℤ ℚ A.points)]
    [IsScalarTower ℚ D (TensorProduct ℤ ℚ A.points)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (T₀ : D → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (T₁ : D → (ρ → ℚ_[p]) →ₗ[ℚ_[p]] (ρ → ℚ_[p]))
    (hT : ∀ (d : D) (v : ρ → ℚ), T₀ d v = d • v)
    (hext : ∀ d (v : ρ → ℚ), T₁ d (fun i => algebraMap ℚ ℚ_[p] (v i)) =
      fun i => algebraMap ℚ ℚ_[p] (T₀ d v i))
    [Module D (TensorProduct ℤ ℚ (A.pointsOver K))]
    (hinc : ∀ (d : D) (v : TensorProduct ℤ ℚ A.points),
      rationalLift ((rationalTensor _).comp (A.extend K)) (d • v) =
        d • rationalLift ((rationalTensor _).comp (A.extend K)) v)
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (hfun : ∀ (d : D) (v : TensorProduct ℤ ℚ A.points),
      rationalLift (log.comp (A.extend ℚ_[p])) (d • v) =
        T₁ d (rationalLift (log.comp (A.extend ℚ_[p])) v))
    (equiv : B.points ≃+ ((Fin (finrank D (TensorProduct ℤ ℚ A.points))) → A.pointsOver K))
    (maps : AddSubgroup (((Fin (finrank D (TensorProduct ℤ ℚ A.points))) → (A.pointsOver K)) →+ (A.pointsOver K)))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : (A.pointsOver K) => n • z))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, rationalTensor _ (rowComponent f i z) = d • rationalTensor _ z)
    (hsplit : ∀ v : (Fin (finrank D (TensorProduct ℤ ℚ A.points))) → A.points,
              let x := fun i => A.extend K (v i)
              letI := powerTopology B equiv
              let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
                (powerTranslate B equiv) (powerNeg B equiv)) (powerTranslate B equiv) (powerNeg B equiv)
              C ≠ ⊤ → HasQuasiProjection C maps)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (f : B.points →+ (Fin g → E)) (hn : B.normalizedLog p C f)
    (sel : (Fin (finrank D (TensorProduct ℤ ℚ A.points))) × ρ ≃ Fin g)
    (hz : ∀ (v : (Fin (finrank D (TensorProduct ℤ ℚ A.points))) → A.points) (i : (Fin (finrank D (TensorProduct ℤ ℚ A.points))) × ρ),
      f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
      algebraMap ℚ_[p] E (log (A.extend ℚ_[p] (v i.1)) i.2))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  obtain ⟨v, b, hb⟩ := exists_point_basis A.points D
  let j : (TensorProduct ℤ ℚ A.points) →ₗ[D] (TensorProduct ℤ ℚ (A.pointsOver K)) :=
    { toFun := rationalLift ((rationalTensor _).comp (A.extend K))
      map_add' := map_add _
      map_smul' := hinc }
  refine chart_of_allPlaces p main hd A B b T₀ T₁ hT hext
    (rationalLift (log.comp (A.extend ℚ_[p]))) hfun equiv
    (fun i => A.extend K (v i)) (rationalTensor _) j
    (rationalLift_injective (A.extend K) (A.extend_injective K)) ?_
    maps hproj hsurj components (hsplit v) C hc f hn sel ?_ log hlog ?_ Γ U hU
  · intro i
    rw [← hb i]
    exact (rationalLift_apply ((rationalTensor _).comp (A.extend K)) (v i)).symm
  · intro i
    rw [← hb i.1, rationalLift_apply]
    exact hz v i
  · intro x
    exact (rationalLift_apply (log.comp (A.extend ℚ_[p])) x).symm

end
end Q484.Rank


