import Q484.Rank.DescentChart
import Q484.Rank.TangentAction
import Q484.Rank.EndCharZero

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] geoModule rationalPointModule endTensorModule endTensorTower

theorem integral_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] [Nontrivial (A.pointsOver K)]
    (hmilne : A.MilneFiniteFlat)
    (hiso : ∀ s : endRing A K, s ≠ 0 → Function.Surjective s.val ∧ Finite s.val.ker)
    (hfactor : ∀ s : endRing A K, s ≠ 0 → ∀ (u : AddMonoid.End (A.pointsOver K)) (n : ℕ),
      (∀ x, u (s.val x) = n • x) → u ∈ endRing A K)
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
  letI := endRing_charZero A K (A.milne_surjective_over K hmilne)
  letI := tangentModule t
  letI := tangentTower t
  exact descent_chart_of_allPlaces p main hd A B (endRing_inverse A K hiso hfactor)
    (tangentAction t) (tangentExtension ℚ_[p] t) (fun _ _ => rfl)
    (tangentExtension_apply ℚ_[p] t) log hlog hfun equiv hmilne geometric
    geometricEnd hgalois hgeom hdesc hcomp C hc f hn sel hz Γ U hU

end
end Q484.Rank
