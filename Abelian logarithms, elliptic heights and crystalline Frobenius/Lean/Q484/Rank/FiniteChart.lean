import Q484.Rank.DescentChart
import Q484.Rank.TangentAction
import Q484.Rank.TangentFinite
import Q484.Rank.EndCharZero
import Q484.Rank.EndDomain
import Q484.Rank.EndEvaluation
import Q484.Rank.TensorDomain
import Q484.Rank.FiniteByPoint
import Q484.Rank.FiniteInverse
import Q484.Rank.ZeroChart

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] geoModule rationalPointModule endTensorModule endTensorTower

/-- The rank-zero branch needs only continuity. In positive rank, evaluation
at any nontorsion point bounds the dimension of the rational endomorphism
algebra, so no inverse descent theorem or Hom rank bound is needed. -/
theorem finite_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hmilne : A.MilneFiniteFlat)
    (hfin : ∀ s : endRing A K, s ≠ 0 → Finite s.val.ker)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (hfun : ∀ (s : endRing A K) (x : A.points),
      tangentExtension ℚ_[p] t (rationalTensor _ s) (log (A.extend ℚ_[p] x)) = log (A.extend ℚ_[p] (s • x)))
    (equiv : B.points ≃+ ((powerIndex A K) → A.pointsOver K))

    (geometric : AddSubgroup ((powerIndex A K → A.pointsOver K) →+ A.pointsOver K))
    (geometricEnd : Set (AddMonoid.End (A.pointsOver K)))
    (hgalois : letI := powerTopology B equiv
               ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : powerIndex A K → A.pointsOver K => σ • y))
    (hgeom : ∀ f ∈ geometric, ∀ i, rowComponent f i ∈ geometricEnd)
    (hdesc : ∀ u ∈ geometricEnd, (∀ (σ : K ≃ₐ[ℚ] K) x, u (σ • x) = σ • u x) → u ∈ endRing A K)
    (hcomp : ∀ v : (powerIndex A K) → A.points,
      let x := fun i => A.extend K (v i)
      letI := powerTopology B equiv
      let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
        (powerTranslate B equiv) (powerNeg B equiv)) (powerTranslate B equiv) (powerNeg B equiv)
      C ≠ ⊤ → (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ C, σ • y ∈ C) →
      ∃ L : AddSubgroup ((powerIndex A K) → A.pointsOver K),
        (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ L, σ • y ∈ L) ∧
        Function.Surjective (complementAddition C L) ∧
        Finite (complementAddition C L).ker ∧
        ∀ (f : ((powerIndex A K) → A.pointsOver K) →+ A.pointsOver K) (i : (powerIndex A K)) (n : ℕ),
          (∀ (a : C) (b : L), f ((a : (powerIndex A K) → A.pointsOver K) + (b : (powerIndex A K) → A.pointsOver K)) =
            n • (a : (powerIndex A K) → A.pointsOver K) i) → f ∈ geometric)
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
  have hs := A.milne_surjective_over K hmilne
  letI := endRing_charZero A K hs
  letI := rationalTensor_noZeroDivisors (endRing_zero_of_mul_eq_zero A K hs hfin)
  letI := finite_by_point (S := endRing A K) x (endRing_zero_of_evaluation A K hfin x hx)
  have hinv := finiteInverse (end_tensor_injective A K hs)
  letI := tangentModule t
  letI := tangentTower t
  exact descent_chart_of_allPlaces p main hd A B hinv
    (tangentAction t) (tangentExtension ℚ_[p] t) (fun _ _ => rfl)
    (tangentExtension_apply ℚ_[p] t) log hlog hfun equiv hmilne geometric
    geometricEnd hgalois hgeom hdesc hcomp C hc f hn sel hz Γ U hU

end
end Q484.Rank
