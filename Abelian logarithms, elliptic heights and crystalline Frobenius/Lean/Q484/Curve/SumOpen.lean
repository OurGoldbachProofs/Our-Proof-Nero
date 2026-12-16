import Q484.Curve.SumOpenAffine
import Q484.Curve.CurveDominantSum

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Local Q484.TangentBase
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {g : ℕ} {A : AbelianVariety F}
    {Y : Over (Spec (.of F))} [IsIntegral Y.left] [IsIntegral A.variety.left]

set_option maxHeartbeats 3000000 in
theorem curve_dominant_sum_open [LocallyOfFiniteType Y.hom]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra F L]
    (X : Over (Spec (.of F))) (U : X.left.Opens) [Nonempty U] (morph : X ⟶ A.variety)
    (C : A.parameters (Fin g)) (good : A.goodParameters C) (hC : IsAffineOpen C.U)
    (π : Fin g → (Y ⟶ X)) [∀ i, IsDominant (π i).left] (f : Y ⟶ A.variety) [IsDominant f.left]
    (hf : Additive.ofMul f = ∑ i, (Additive.ofMul (π i ≫ morph) : schemePoints A.variety Y))
    (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A.variety.left) (Δ : X.left ⟶ Z)
    (hp : IsPullback π₁ π₂ X.hom X.hom) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    (hglobal : ∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
        q ≫ π₁ = u.left → q ≫ π₂ = v.left →
        q ≫ diff = ((u ≫ morph) * (v ≫ morph)⁻¹).left)
    (W : Z.Opens) (hD : W ≤ diff ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W) :
    ∃ ev : Fin g → Γ(X.left,U) →ₐ[F] F,
      ∀ w : Fin g → F, ∃ v : Fin g → Γ(Z,W) →+* DualNumber F,
        (∀ i a, (v i a).fst = ev i (Δ.appLE W U hΔ a)) ∧
        (∀ j, ∑ i, (v i (diff.appLE C.U W hD (C.coord j))).snd = w j) := by
  obtain ⟨V,hV,hne,hd,hft,h,hπ⟩ := sum_open X U C π f
  exact curve_dominant_sum p L X U morph C good hC π f hf V hV h hπ Z π₁ π₂ diff Δ
    hp d₁ d₂ hglobal W hD hΔ

end Q484.Curve


