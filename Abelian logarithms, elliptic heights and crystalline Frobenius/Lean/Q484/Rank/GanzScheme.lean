import Q484.Rank.EndByPoint
import Q484.Rank.SchemeChart
import Q484.Rank.GanzRational

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace
open scoped Classical CategoryTheory.MonObj
noncomputable section

attribute [local instance] geoModule rationalPointModule endTensorModule endTensorTower

/-- Rational rank using the image of the rational scheme endomorphism ring.
The isogeny hypothesis is imposed only on integral nonzero endomorphisms. -/
theorem ganz_scheme_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [CharZero (endRing A K)]
    [Fintype ρ]
    (hinv : ∀ s : endRing A K, s ≠ 0 → ∃ (t : endRing A K) (n : ℕ), 0 < n ∧
      s * t = n • (1 : endRing A K) ∧ t * s = n • (1 : endRing A K))
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [Module (rationalEnds A K) (ρ → ℚ)] [IsScalarTower ℚ (rationalEnds A K) (ρ → ℚ)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (T₀ : (rationalEnds A K) → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (T₁ : (rationalEnds A K) →+ (ρ → ℚ_[p]) →ₗ[ℚ_[p]] (ρ → ℚ_[p]))
    (hT : ∀ (d : (rationalEnds A K)) (v : ρ → ℚ), T₀ d v = d • v)
    (hext : ∀ d (v : ρ → ℚ), T₁ d (fun i => algebraMap ℚ ℚ_[p] (v i)) =
      fun i => algebraMap ℚ ℚ_[p] (T₀ d v i))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (hfun : ∀ (s : endRing A K) (x : A.points),
      T₁ (rationalTensor _ s) (log (A.extend ℚ_[p] x)) = log (A.extend ℚ_[p] (s • x)))
    (equiv : B.points ≃+ ((Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) → A.pointsOver K))
    (maps : AddSubgroup (((Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) → (A.pointsOver K)) →+ (A.pointsOver K)))
    (hi : Function.Injective (rationalTensor (endRing A K)))
    (hrows : ∀ f ∈ maps, ∀ i, rowComponent f i ∈ endRing A K)
    (hdetect : ∀ v : (Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) → A.points,
              let x := fun i => A.extend K (v i)
              letI := powerTopology B equiv
              ¬ Dense (AddSubgroup.zmultiples x : Set (Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points)) → A.pointsOver K)) →
                ∃ f ∈ maps, f ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m • f x = 0)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (f : B.points →+ (Fin g → E)) (hn : B.normalizedLog p C f)
    (sel : (Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) × ρ ≃ Fin g)
    (hz : ∀ (v : (Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) → A.points) (i : (Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))) × ρ),
      f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
      algebraMap ℚ_[p] E (log (A.extend ℚ_[p] (v i.1)) i.2))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  let alg : Algebra ℚ (rationalEnds A K) := inferInstance
  letI := rationalEndDivisionRing hinv
  letI : Algebra ℚ (rationalEnds A K) := alg
  letI : CharZero (rationalEnds A K) := charZero_of_injective_algebraMap (algebraMap ℚ (rationalEnds A K)).injective

  exact @ganz_rational_chart_of_allPlaces p _ K E _ _ _ _ _ _ _ _ _ _ main hd A B (rationalEnds A K) ρ _ alg _ _ (endTensorModule (endRing A K) A.points) (endTensorTower (endRing A K) A.points) _ _ _ _ _ _ T₀ T₁ hT hext (endTensorModule (endRing A K) (A.pointsOver K))
    (rationalLift_endTensor_smul (A.extend K) (extend_rationalPoint_smul A K))
    log hlog (rationalLift_endTensor (log.comp (A.extend ℚ_[p])) T₁ hfun)
    equiv maps (rows_by_tensor_injective A K maps hrows hi)
    hdetect g C hc f hn sel hz Γ U hU

end
end Q484.Rank

