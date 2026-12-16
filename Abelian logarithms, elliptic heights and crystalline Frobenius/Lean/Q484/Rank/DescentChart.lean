import Q484.Rank.SchemeChart
import Q484.Rank.PowerComplement
import Q484.Rank.CanonicalRows

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] geoModule rationalPointModule endTensorModule endTensorTower

abbrev powerIndex (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] :=
  Fin (finrank (rationalEnds A K) (TensorProduct ℤ ℚ A.points))

theorem descent_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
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
    (equiv : B.points ≃+ ((powerIndex A K) → A.pointsOver K))
    (hmilne : A.MilneFiniteFlat)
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
  exact scheme_chart_of_allPlaces p main hd A B hinv T₀ T₁ hT hext log hlog hfun
    equiv (canonicalRows A K _) (canonicalRows_projection A K _) hmilne
    (fun _ hf i => hf i)
    (fun v => split_of_isogeny _ _ (power_complement_isogeny A B equiv _ geometric hgalois
      (canonicalRows_descent A K _ geometric geometricEnd hgeom hdesc) hcomp v))
    C hc f hn sel hz Γ U hU

end
end Q484.Rank

