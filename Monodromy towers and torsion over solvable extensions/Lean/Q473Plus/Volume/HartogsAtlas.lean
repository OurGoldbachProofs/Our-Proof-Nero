import Q473Plus.Volume.AtlasIdentification
import Q473Plus.Volume.Hartogs
import Q473Plus.Volume.CanonicalOverlaps

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]






local instance overlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_to_atlas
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
        @Scheme.germToFunctionField X _ (U i ⊓ V j) h' (t i j) = ↑(b j))
    [∀ j, IsNoetherianRing Γ(X, V j)] [∀ j, IsIntegrallyClosed Γ(X, V j)]
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (pull : A →ₗ[ℂ] X.functionField) (hinj : Function.Injective pull)
    (reg : ∀ s : A, ∀ j, ∀ P : Ideal Γ(X, V j), P.IsPrime → P.height ≤ 1 →
      ∃ d ∉ P, ∃ y : Γ(X, V j), pull s * X.germToFunctionField (V j) d =
        ↑(b j) * X.germToFunctionField (V j) y) :
    ∃ f : A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p)) l),
      Function.Injective f := by
  let e := atlas_identification X U V a b hU hV hW aff aff' cov cov' l hl t ht
  let F := pull.codRestrict _ (fun x => hartogs_frames X V b hV aff' (pull x) (reg x))
  refine ⟨e.symm.toLinearMap.comp F, ?_⟩
  intro x y h
  exact hinj (congrArg Subtype.val (e.symm.injective h))

end Q473Plus.Volume.Cartier
