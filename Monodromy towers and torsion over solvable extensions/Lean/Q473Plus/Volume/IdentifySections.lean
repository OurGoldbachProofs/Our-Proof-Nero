import Q473Plus.Volume.AtlasUnits
import Q473Plus.Volume.SchemeFrames

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I O : Type} (U : I → X.Opens) (W : O → X.Opens)
    [∀ i, Nonempty (U i)] [∀ o, Nonempty (W o)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ o, Algebra ℂ Γ(X, W o)]
    (left right : O → I) (l : ∀ o, W o ≤ U (left o)) (r : ∀ o, W o ≤ U (right o))
    (a : ∀ o, Γ(X, W o)ˣ) (w : I → X.functionFieldˣ)

noncomputable def identify_sections
    (i₀ : I) (meet : ∀ i, ∃ o, left o = i₀ ∧ right o = i)
    (F : ∀ o, Γ(X, U (left o)) →ₐ[ℂ] Γ(X, W o))
    (G : ∀ o, Γ(X, U (right o)) →ₐ[ℂ] Γ(X, W o))
    (hF : ∀ o s, F o s = X.presheaf.map (homOfLE (l o)).op s)
    (hG : ∀ o s, G o s = X.presheaf.map (homOfLE (r o)).op s)
    (h : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hw : ∀ o, (↑(w (left o)) : X.functionField) * X.germToFunctionField (W o) (a o) =
      ↑(w (right o)))
    {J : Type} (V : J → X.Opens) [∀ j, Nonempty (V j)]
    [∀ j, Algebra ℂ Γ(X, V j)] (b : J → X.functionFieldˣ)
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (aff : ∀ i, IsAffineOpen (U i)) (aff' : ∀ j, IsAffineOpen (V j))
    (cov : ∀ x : X, ∃ i, x ∈ U i) (cov' : ∀ x : X, ∃ j, x ∈ V j)
    (t : ∀ i j, Γ(X, U i ⊓ V j)ˣ)
    (ht : ∀ i j, ∀ h' : Nonempty ((U i ⊓ V j) : X.Opens),
      (↑(w i) : X.functionField) *
        @Scheme.germToFunctionField X _ (U i ⊓ V j) h' (t i j) = ↑(b j)) :
    frameSections (R := fun i => (Γ(X, U i) : Type)) (T := fun o => (Γ(X, W o) : Type))
      left right F G a ≃ₗ[ℂ]
      ↥(⨅ j, LinearMap.range (genericSection X V b j (hV j))) := by
  obtain ⟨uv, vu⟩ := compatible_units X U V w b t ht
  exact (schemeFrames X U W left right l r a w i₀ meet F G hF hG h hw).trans
    (LinearEquiv.ofEq _ _ (atlas_equality X U V w b h hV aff aff' cov cov' uv vu))

end Q473Plus.Volume.Cartier
