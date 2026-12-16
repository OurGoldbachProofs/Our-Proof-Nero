import Q484.Geometry.Statement

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem stollDualConst {k : Type} [Field k]
    (X : Over (Spec (.of k))) (A : AbelianVariety k) (f : X ⟶ A.variety)
    (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (diff : Z ⟶ A.variety.left) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    (hglobal : ∀ (T : Over (Spec (.of k))) (u v : T ⟶ X) (q : T.left ⟶ Z),
      q ≫ π₁ = u.left → q ≫ π₂ = v.left →
      q ≫ diff = ((u ≫ f) * (v ≫ f)⁻¹).left)
    {n : ℕ} (chart : A.parameters (Fin n)) : ⊤ ≤ (Δ ≫ diff) ⁻¹ᵁ chart.U := by
  let s : X ⟶ fieldSource k := Over.homMk X.hom (Category.comp_id _)
  have he : Δ ≫ diff = X.hom ≫ A.origin.left := by
    rw [hglobal X (𝟙 X) (𝟙 X) Δ d₁ d₂,mul_inv_cancel]
    exact congrArg (fun a : X ⟶ A.variety => a.left)
      (MonObj.comp_one (M := A.variety) s).symm
  rw [he]
  intro x _
  change A.origin.left (X.hom x) ∈ chart.U
  rw [show X.hom x = (⊥ : PrimeSpectrum k) from Subsingleton.elim (α := PrimeSpectrum k) _ _]
  exact chart.he

end Q484.Curve
