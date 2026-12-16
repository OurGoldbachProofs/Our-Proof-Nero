import Q484.Curve.MapThreshold

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 900000

theorem stollGenericCoordinates {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [Algebra Γ(X.left,U) K] (t : Γ(X.left,U))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g)) (morph : X ⟶ A₀.variety)
    (z : Fin g → K) (δ : Derivation F K K) (ht : δ (algebraMap Γ(X.left,U) K t) = 1)
    (hd : IsMapDifferential X U t A₀ C₀ morph
      (diagonalForms (F := F) (algebraMap Γ(X.left,U) K t) z)) :
  ∃ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A₀.variety.left)
    (Δ : X.left ⟶ Z), IsPullback π₁ π₂ X.hom X.hom ∧
    Δ ≫ π₁ = 𝟙 _ ∧ Δ ≫ π₂ = 𝟙 _ ∧
    (∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
      q ≫ π₁ = u.left → q ≫ π₂ = v.left →
      q ≫ diff = ((u ≫ morph) * (v ≫ morph)⁻¹).left) ∧
    ∃ (W : Z.Opens) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
      (hD : W ≤ diff ⁻¹ᵁ C₀.U) (hΔ : U ≤ Δ ⁻¹ᵁ W) (r : Fin g → Γ(Z,W)),
      (∀ i, diff.appLE C₀.U W hD (C₀.coord i) =
        (π₁.appLE U W hp t - π₂.appLE U W hq t) * r i) ∧
      ∀ i, z i = algebraMap Γ(X.left,U) K (Δ.appLE W U hΔ (r i)) := by
  obtain ⟨Z,π₁,π₂,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,he⟩ := hd
  refine ⟨Z,π₁,π₂,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,?_⟩
  intro i
  rw [← diagonalForms_proj _ z δ ht i,he,diagonalForms_proj _ _ δ ht i]

end Q484.Curve
