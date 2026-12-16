import Q484.Rank.WaldschmidtGeometry
import Q484.Rank.GeometricDescent
import Q484.Rank.GeometricDefinition
import Q484.Rank.BaseReduced
import Q484.Rank.PowerAdd

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_descent_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hmilne : A.MilneFiniteFlat)
    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (hderiv : ∀ s : endRing A K, HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] t (rationalTensor _ s))) 0)
    (P : AbelianVariety ℚ)
    (π : powerIndex A K → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A K => A.variety) P.variety π))
    (biso : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (hebase : biso.hom ≫ pullback.snd _ _ = B.variety.hom)
    (hm : powerMultiplicative P K B biso hebase)
    [Countable (geometricEndomorphisms A K)]
    [Smooth (A.variety ⊗ A.variety).hom]
    (hr : let q := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
          IsReduced (pullback q q : Scheme))
    (Y : AddSubgroup (powerIndex A K → A.pointsOver K) → Type)
    [∀ H, AddCommGroup (Y H)]
    (hpolar : letI := powerTopology B (powerCoordinates A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm))
              ∀ H : AddSubgroup (powerIndex A K → A.pointsOver K),
              IsClosed (H : Set (powerIndex A K → A.pointsOver K)) →
              IsConnected (H : Set (powerIndex A K → A.pointsOver K)) → H ≠ ⊤ →
              ∃ φ : (powerIndex A K → A.pointsOver K) →+ Y H,
                Function.Surjective (φ.comp H.subtype) ∧ Finite (φ.comp H.subtype).ker ∧
                ∀ n : ℕ, 0 < n → ∀ u : Y H →+ H, (∀ a : H, u (φ a) = n • a) →
                ∀ i j, rowComponent ((detectorProjection i).comp
                  (H.subtype.comp (u.comp φ))) j ∈ geometricEndomorphisms A K)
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
        ((powerCoordinates A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm)).symm (fun j => A.extend K (v j))) (sel i) =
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
  letI := baseOver_reduced A K
  letI := reduced_smooth_scheme (A.variety ⊗ A.variety).hom
  exact waldschmidt_geometry_of_allPlaces p main hd A B hmilne simple
    t log hlog V hv exp hinv hderiv P π h biso hebase
    (powerBaseEquiv_add P K B biso hebase hm)
    (geometric_end_definition A K) (geometric_end_descent A K hr)
    Y hpolar C hc sel D hD c d hchart hreg hparam hz he ha hb W hW hmatch Γ

end
end Q484.Rank
