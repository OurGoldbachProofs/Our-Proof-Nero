import Q484.Rank.ProjectionChart
import Q484.Rank.SimpleEnd
import Q484.Rank.ChosenEnd
import Q484.Rank.PowerLog

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace Filter
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem simple_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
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

    (hsplit : ∀ v : powerIndex A K → A.points,
      let x := fun i => A.extend K (v i)
      letI := powerTopology B equiv
      let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
        (powerTranslate B equiv) (powerNeg B equiv)) (powerTranslate B equiv) (powerNeg B equiv)
      C ≠ ⊤ → HasQuasiProjection C (canonicalRows A K (powerIndex A K)))
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (sel : (powerIndex A K) × ρ ≃ Fin g)
    (D : A.parameters ρ)
    (hnorm : ∀ x : A.points, ParameterLimit (K := ℚ_[p]) p (A.parameterValues D) x
      (log (A.extend ℚ_[p] x)))
    (hmatch : ∀ v : powerIndex A K → A.points, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      ∀ᶠ k : ℕ in atTop, ∀ i : powerIndex A K × ρ,
        B.parameterValues (L := E) C
          (equiv.symm (fun j => A.extend K ((p^k) • ((m*n) • v j)))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D ((p^k) • ((m*n) • v i.1)) i.2))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  obtain ⟨f, hn, _⟩ := main K p E hd B g C hc
  exact projection_chart_of_allPlaces p main hd A B hmilne
    (endRing_finite_ker_of_simple A K tr inv hgal simple hclosed) t log hlog
    (integral_chart_hfun p A t log V hv exp hinv (chosenEnd A K ℚ_[p])
      (chosenEnd_extend A K ℚ_[p]) hderiv) equiv hsplit C hc f hn sel
    (power_log_coords p A B D log hnorm equiv C f hn sel hmatch) Γ U hU

end
end Q484.Rank
