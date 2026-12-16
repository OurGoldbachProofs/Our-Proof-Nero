import Q484.Rank.WaldschmidtExp
import Q484.Rank.PadicInjective
import Q484.Geometry.LocalExp

namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_local_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)

    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
    (P : AbelianVariety ℚ)
    (π : powerIndex A K → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A K => A.variety) P.variety π))
    (biso : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (hebase : biso.hom ≫ pullback.snd _ _ = B.variety.hom)
    (hm : powerMultiplicative P K B biso hebase)
    (hg : ganzDetector P K)
    {n : ℕ} (D : A.parameters (Fin n)) (hD : A.goodParameters D) :
    ∃ exp : (Fin n → ℚ_[p]) → A.pointsOver ℚ_[p],
      HasFDerivAt (padicValues A p D ∘ exp) (ContinuousLinearMap.id ℚ_[p] (Fin n → ℚ_[p])) 0 ∧
    ∃ (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p])) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
      (∀ y ∈ V, exp (log y) = y) ∧ IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))) ∧
      ∀ Γ : AddSubgroup A.points,
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (Fin n → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (Fin n → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (Fin n → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y)) := by
  obtain ⟨exp,he,he0,hadd,hparam,hreg⟩ :=
    VectorExtension.local_exp p ℚ_[p] A.trivialExtension D (A.trivial_goodParameters D hD)
  exact ⟨exp, hparam, waldschmidt_exp_of_allPlaces p main hd A B simple P π h biso hebase hm hg
    D hD exp he he0 hadd (padicValues_injective A p D hD) hreg hparam⟩

end
end Q484.Rank
