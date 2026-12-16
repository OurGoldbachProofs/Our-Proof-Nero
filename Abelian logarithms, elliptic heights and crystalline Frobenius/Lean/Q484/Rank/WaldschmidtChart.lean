import Q484.Rank.GeometricChart
import Q484.Rank.AnalyticImage
import Q484.Rank.RationalLimit
import Q484.Rank.PolarizationRestriction
import Q484.Rank.GeomRows
import Q484.Rank.FiniteConjugate

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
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
    (R : AddSubgroup (AddMonoid.End (A.pointsOver K)))
    (hstable : ∀ σ : K ≃ₐ[ℚ] K, ∀ u ∈ R, conjugateAdd σ u ∈ R)
    (hdefinition : ∀ u ∈ R, ∃ (r : ℕ) (a : Fin r → K),
      ∀ σ : K ≃ₐ[ℚ] K, (∀ i, σ (a i) = a i) → ∀ x, u (σ • x) = σ • u x)
    (hdesc : ∀ u ∈ R, (∀ (σ : K ≃ₐ[ℚ] K) x, u (σ • x) = σ • u x) → u ∈ endRing A K)
    (Y : AddSubgroup (powerIndex A K → A.pointsOver K) → Type)
    [∀ H, AddCommGroup (Y H)]
    (hpolar : letI := powerTopology B equiv
              ∀ H : AddSubgroup (powerIndex A K → A.pointsOver K),
              IsClosed (H : Set (powerIndex A K → A.pointsOver K)) →
              IsConnected (H : Set (powerIndex A K → A.pointsOver K)) → H ≠ ⊤ →
              ∃ φ : (powerIndex A K → A.pointsOver K) →+ Y H,
                Function.Surjective (φ.comp H.subtype) ∧ Finite (φ.comp H.subtype).ker ∧
                ∀ n : ℕ, 0 < n → ∀ u : Y H →+ H, (∀ a : H, u (φ a) = n • a) →
                ∀ i j, rowComponent ((detectorProjection i).comp
                  (H.subtype.comp (u.comp φ))) j ∈ R)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (sel : (powerIndex A K) × ρ ≃ Fin g)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (c : A.pointsOver ℚ_[p] → (ρ → ℚ_[p])) (d : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (hchart : ∀ x ∈ V, d (c x) = x)
    (hreg : ∀ x : A.points, A.extend ℚ_[p] x ∈ V →
      c (A.extend ℚ_[p] x) = A.parameterValues (L := ℚ_[p]) D x)
    (hparam : HasFDerivAt (c ∘ exp) (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (hz : c (exp 0) = 0)
    (he : ContinuousOn exp (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (c '' (V : Set (A.pointsOver ℚ_[p]))))
    (hb : AnalyticOnNhd ℚ_[p] (c ∘ exp) (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (W : AddSubgroup (A.pointsOver ℚ_[p])) (hW : IsOpen (W : Set (A.pointsOver ℚ_[p])))
    (hmatch : ∀ v : (powerIndex A K) → A.points, (∀ j, A.extend ℚ_[p] (v j) ∈ W) →
      ∀ i : (powerIndex A K) × ρ, B.parameterValues (L := E) C
        (equiv.symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D (v i.1) i.2))
    (Γ : AddSubgroup A.points) :
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (ρ → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (c '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (c x) = (e x).val) ∧
      (∃ g : S → (ρ → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = c (e.symm y)) := by
  have ho : ∀ u ∈ R, (Set.range (fun σ : K ≃ₐ[ℚ] K => conjugateAdd σ u)).Finite := by
    intro u hu
    obtain ⟨r, a, hfix⟩ := hdefinition u hu
    exact finite_conjugateAdd_of_definition u a hfix
  let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
    (V : Set (A.pointsOver ℚ_[p]))
  refine analytic_image p Z (V : Set (A.pointsOver ℚ_[p])) Set.inter_subset_right
    log exp hlog he hinv c d hchart ha hb _ ?_
  refine geometric_chart_of_allPlaces p main hd A B hmilne tr inv hgal simple hclosed
    t log hlog V hv exp hinv hderiv equiv hgalPower (geomRows (powerIndex A K) R)
    (R : Set (AddMonoid.End (A.pointsOver K))) (geomRows_stable _ R hstable)
    (fun _ hf i => hf i) hdesc ?_ C hc sel D hD
    (rational_parameter_limit p A D log V hv exp hinv c hreg hparam hz) W hW hmatch Γ V hv
  intro H hcl hcon hp
  obtain ⟨φ, hs, hf, hfactor⟩ := hpolar H hcl hcon hp
  exact polarization_restriction (G := K ≃ₐ[ℚ] K) H (geomRows (powerIndex A K) R)
    φ hs hf (fun n hn u hu i j => hfactor n hn u hu i j) (geomRows_finite _ R ho)

end
end Q484.Rank
