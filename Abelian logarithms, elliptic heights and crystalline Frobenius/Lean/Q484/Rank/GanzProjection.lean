import Q484.Rank.ProjectionChart
import Q484.Rank.GanzScheme

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] geoModule rationalPointModule endTensorModule endTensorTower

/-- The rank-zero branch needs only continuity. In positive rank, evaluation
at any nontorsion point bounds the dimension of the rational endomorphism
algebra, so no inverse descent theorem or Hom rank bound is needed. -/
theorem ganz_projection_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hfin : ∀ s : endRing A K, s ≠ 0 → Finite s.val.ker)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (hfun : ∀ (s : endRing A K) (x : A.points),
      tangentExtension ℚ_[p] t (rationalTensor _ s) (log (A.extend ℚ_[p] x)) = log (A.extend ℚ_[p] (s • x)))
    (equiv : B.points ≃+ ((powerIndex A K) → A.pointsOver K))

    (hdetect : ∀ v : powerIndex A K → A.points,
      let x := fun i => A.extend K (v i)
      letI := powerTopology B equiv
      ¬ Dense (AddSubgroup.zmultiples x : Set (powerIndex A K → A.pointsOver K)) →
        ∃ f ∈ canonicalRows A K (powerIndex A K), f ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m • f x = 0)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (f : B.points →+ (Fin g → E)) (hn : B.normalizedLog p C f)
    (sel : (powerIndex A K) × ρ ≃ Fin g)
    (hz : ∀ (v : (powerIndex A K) → A.points) (i : (powerIndex A K) × ρ),
      f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
      algebraMap ℚ_[p] E (log (A.extend ℚ_[p] (v i.1)) i.2))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  rcases subsingleton_or_nontrivial (TensorProduct ℤ ℚ A.points) with hzero | hpos
  · letI := hzero
    exact zero_chart p A log hlog Γ U
  letI := hpos
  obtain ⟨x, hx⟩ := exists_nontorsion A.points
  letI : Nontrivial (A.pointsOver K) := by
    refine ⟨A.extend K x, A.extend K 0, ?_⟩
    intro h
    exact hx ((congrArg (rationalTensor A.points) (A.extend_injective K h)).trans (map_zero _))
  have hi := tensor_injective_by_point A K hfin x hx
  letI := charZero_by_point A K x hx
  letI := rationalTensor_noZeroDivisors (domain_by_point A K hfin x hx)
  letI := finite_by_point (S := endRing A K) x (endRing_zero_of_evaluation A K hfin x hx)
  have hinv := finiteInverse hi
  letI := tangentModule t
  letI := tangentTower t
  exact ganz_scheme_chart_of_allPlaces p main hd A B hinv
    (tangentAction t) (tangentExtension ℚ_[p] t) (fun _ _ => rfl)
    (tangentExtension_apply ℚ_[p] t) log hlog hfun equiv
    (canonicalRows A K _) hi
    (fun _ hf i => hf i) hdetect C hc f hn sel hz Γ U hU

end
end Q484.Rank



