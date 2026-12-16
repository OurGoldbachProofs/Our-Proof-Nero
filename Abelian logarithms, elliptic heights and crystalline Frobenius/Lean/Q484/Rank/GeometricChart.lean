import Q484.Rank.PowerProjection
import Q484.Rank.LieDimension
import Q484.Rank.LocalPower
import Q484.Rank.ProjectionChart
import Q484.Rank.SimpleEnd
import Q484.Rank.ChosenEnd
import Q484.Rank.PowerLog

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace Filter
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem geometric_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hmilne : A.MilneFiniteFlat)
    [TopologicalSpace (A.pointsOver K)]
    [NoetherianSpace (A.pointsOver K)]
    (tr : ∀ a : A.pointsOver K, Continuous (fun y : A.pointsOver K => a + y))
    (inv : Continuous (fun y : A.pointsOver K => -y))
    (hgal : ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : A.pointsOver K => σ • y))
    (simple : ∀ H : AddSubgroup (A.pointsOver K), IsClosed (H : Set (A.pointsOver K)) →
      IsConnected (H : Set (A.pointsOver K)) →
      (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ H, σ • y ∈ H) → H = ⊥ ∨ H = ⊤)
    (hclosed : ∀ s : endRing A K, IsClosed (s.val.ker : Set (A.pointsOver K)))
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (hderiv : ∀ s : endRing A K, HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] t (rationalTensor _ s))) 0)
    (equiv : B.points ≃+ ((powerIndex A K) → A.pointsOver K))

    (hgalPower : letI := powerTopology B equiv
          ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : (powerIndex A K) → A.pointsOver K => σ • y))
    (geometric : AddSubgroup (((powerIndex A K) → A.pointsOver K) →+ A.pointsOver K))
    (geometricEnd : Set (AddMonoid.End (A.pointsOver K)))
    (hstable : ∀ σ : K ≃ₐ[ℚ] K, ∀ f ∈ geometric, conjugateAdd σ f ∈ geometric)
    (hgeom : ∀ f ∈ geometric, ∀ i, rowComponent f i ∈ geometricEnd)
    (hdesc : ∀ u ∈ geometricEnd, (∀ (σ : K ≃ₐ[ℚ] K) x, u (σ • x) = σ • u x) → u ∈ endRing A K)
    (hpolar : letI := powerTopology B equiv
              ∀ C : AddSubgroup ((powerIndex A K) → A.pointsOver K),
              IsClosed (C : Set ((powerIndex A K) → A.pointsOver K)) →
              IsConnected (C : Set ((powerIndex A K) → A.pointsOver K)) → C ≠ ⊤ →
              ∃ (n : ℕ) (q : ((powerIndex A K) → A.pointsOver K) →+ ((powerIndex A K) → A.pointsOver K)), 0 < n ∧
                (∀ y, q y ∈ C) ∧ (∀ y ∈ C, q y = n • y) ∧
                (Set.range (fun σ : K ≃ₐ[ℚ] K => conjugateAdd σ q)).Finite ∧
                ∀ i, (detectorProjection i).comp q ∈ geometric)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (sel : (powerIndex A K) × ρ ≃ Fin g)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (hnorm : ∀ x : A.points, ParameterLimit (K := ℚ_[p]) p (A.parameterValues D) x
      (log (A.extend ℚ_[p] x)))
    (W : AddSubgroup (A.pointsOver ℚ_[p])) (hW : IsOpen (W : Set (A.pointsOver ℚ_[p])))
    (hmatch : ∀ v : (powerIndex A K) → A.points, (∀ j, A.extend ℚ_[p] (v j) ∈ W) →
      ∀ i : (powerIndex A K) × ρ, B.parameterValues (L := E) C
        (equiv.symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D (v i.1) i.2))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  rw [← card_eq_lie_finrank A D hD]
  obtain ⟨f, hn, _⟩ := main K p E hd B g C hc
  exact projection_chart_of_allPlaces p main hd A B hmilne
    (endRing_finite_ker_of_simple A K tr inv hgal simple hclosed) t log hlog
    (integral_chart_hfun p A t log V hv exp hinv (chosenEnd A K ℚ_[p])
      (chosenEnd_extend A K ℚ_[p]) hderiv) equiv
    (power_projection A B equiv hgalPower geometric geometricEnd hstable hgeom hdesc hpolar)
    C hc f hn sel
    (local_power_log_coords p A B D log hnorm equiv C f hn sel W hW hmatch) Γ U hU

end
end Q484.Rank

