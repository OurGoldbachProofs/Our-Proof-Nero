import Q473Plus.Volume.SchemeTransition
import Q473Plus.Volume.RationalFrames

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I O : Type} (U : I → X.Opens) (W : O → X.Opens)
    [∀ i, Nonempty (U i)] [∀ o, Nonempty (W o)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ o, Algebra ℂ Γ(X, W o)]
    (left right : O → I) (l : ∀ o, W o ≤ U (left o)) (r : ∀ o, W o ≤ U (right o))
    (a : ∀ o, Γ(X, W o)ˣ) (w : I → X.functionFieldˣ)

noncomputable def genericSection (i : I)
    (h : ∀ z : ℂ, X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z) : Γ(X, U i) →ₗ[ℂ] X.functionField :=
  (↑(w i) : X.functionField) •
    ({ toRingHom := (X.germToFunctionField (U i)).hom
       commutes' := h } : Γ(X, U i) →ₐ[ℂ] X.functionField).toLinearMap

noncomputable def schemeFrames
    (i₀ : I) (meet : ∀ i, ∃ o, left o = i₀ ∧ right o = i)
    (F : ∀ o, Γ(X, U (left o)) →ₐ[ℂ] Γ(X, W o))
    (G : ∀ o, Γ(X, U (right o)) →ₐ[ℂ] Γ(X, W o))
    (hF : ∀ o s, F o s = X.presheaf.map (homOfLE (l o)).op s)
    (hG : ∀ o s, G o s = X.presheaf.map (homOfLE (r o)).op s)
    (h : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hw : ∀ o, (↑(w (left o)) : X.functionField) * X.germToFunctionField (W o) (a o) =
      ↑(w (right o))) :
    frameSections (R := fun i => (Γ(X, U i) : Type)) (T := fun o => (Γ(X, W o) : Type))
      left right F G a ≃ₗ[ℂ]
      ↥(⨅ i, LinearMap.range (genericSection X U w i (h i))) := by
  apply rationalFrames (R := fun i => (Γ(X, U i) : Type)) (T := fun o => (Γ(X, W o) : Type))
    left right F G a (fun i => genericSection X U w i (h i)) i₀ meet
  · intro i s t he
    apply X.germToFunctionField_injective (U i)
    exact mul_left_cancel₀ (w i).ne_zero he
  · intro o s t
    rw [hF, hG]
    exact scheme_transition X (l o) (r o) (a o) (w (left o)) (w (right o)) (hw o) s t

end Q473Plus.Volume.Cartier

