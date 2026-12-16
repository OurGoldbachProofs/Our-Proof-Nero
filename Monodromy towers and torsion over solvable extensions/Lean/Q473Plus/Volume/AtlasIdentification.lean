import Q473Plus.Volume.IdentifySections
import Q473Plus.Volume.CanonicalOverlaps

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]

def overlap (p : I × I) : X.Opens := U p.1 ⊓ U p.2

local instance nonemptyOverlap (p : I × I) : Nonempty (overlap X U p) :=
  overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

noncomputable def atlas_identification
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (hU : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (hW : ∀ p (z : ℂ), X.germToFunctionField (overlap X U p)
      (algebraMap ℂ Γ(X, overlap X U p) z) = algebraMap ℂ X.functionField z)
    (aff : ∀ i, IsAffineOpen (U i)) (aff' : ∀ j, IsAffineOpen (V j))
    (cov : ∀ x : X, ∃ i, x ∈ U i) (cov' : ∀ x : X, ∃ j, x ∈ V j)
    (l : ∀ p, Γ(X, overlap X U p)ˣ)
    (hl : ∀ p, (↑(a p.1) : X.functionField) *
      X.germToFunctionField (overlap X U p) (l p) = ↑(a p.2))
    (t : ∀ i j, Γ(X, U i ⊓ V j)ˣ)
    (ht : ∀ i j, ∀ h' : Nonempty ((U i ⊓ V j) : X.Opens),
      (↑(a i) : X.functionField) *
        @Scheme.germToFunctionField X _ (U i ⊓ V j) h' (t i j) = ↑(b j)) :
    frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p)) l ≃ₗ[ℂ]
      ↥(⨅ j, LinearMap.range (genericSection X V b j (hV j))) := by
  let i₀ := (cov (genericPoint X)).choose
  exact identify_sections X U (overlap X U) Prod.fst Prod.snd
    (fun _ => inf_le_left) (fun _ => inf_le_right) l a i₀
    (fun i => ⟨(i₀, i), rfl, rfl⟩)
    (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
    (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
    (fun _ _ => rfl) (fun _ _ => rfl) hU hl V b hV aff aff' cov cov' t ht

end Q473Plus.Volume.Cartier
