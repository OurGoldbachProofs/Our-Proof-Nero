import Q484.Rank.WaldschmidtParameters
import Q484.Rank.LiePowerBase
import Q484.Rank.PowerFiniteLie
import Q484.Rank.PowerIso
import Q484.Rank.AmbientAbelian
import Q484.Geometry.ProperCompact
import Q484.Spread.ChartEquiv

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_tangent_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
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
    (hg : ganzDetector P K)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (d : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (hchart : ∀ x ∈ V, d (padicValues A p D x) = x)
    (hparam : HasFDerivAt (padicValues A p D ∘ exp)
      (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (he : ContinuousOn exp (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))))
    (hb : AnalyticOnNhd ℚ_[p] (padicValues A p D ∘ exp) (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (Γ : AddSubgroup A.points) :
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (ρ → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (ρ → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y)) := by
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  letI : FiniteDimensional ℚ (lieSpace P.variety P.origin) := powerFiniteLie A P π h D hD
  obtain ⟨T, hT⟩ := Q484.Spread.tangent_equiv (X := P.variety) (Y := B.variety)
    (e := P.origin) (d := B.origin) (biso.hom ≫ pullback.fst _ _)
    (power_iso_origin P K B biso hebase hm) (power_iso_pullback P K B biso hebase)
  exact waldschmidt_parameters_of_allPlaces p main hd A B simple t log hlog V hv exp hinv
    hderiv P π h biso hebase hm hg (powerLieEquiv A P K B π h T)
    (powerLieEquiv_eval A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm) T hT)
    D hD d hchart hparam he ha hb Γ

end
end Q484.Rank

