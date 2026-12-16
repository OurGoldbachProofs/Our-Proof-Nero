import Q473Plus.Volume.BoundaryPrimeAtlas
import Q473Plus.Volume.AtlasIdentification
import Q473Plus.Volume.TensorExtension
import Q473Plus.Volume.GenericCanonicalPull
import Q473Plus.Volume.HeightOneCanonical
import Q473Plus.Volume.CorrectionGerm
import Q473Plus.Volume.TensorFrames
import Q473Plus.Volume.CanonicalOverlaps

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]

local instance genericAtlasOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_generic_canonical_pull
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (hU : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (hW : ∀ p (z : ℂ), X.germToFunctionField (overlap X U p)
      (algebraMap ℂ Γ(X, overlap X U p) z) = algebraMap ℂ X.functionField z)
    (aff : ∀ i, IsAffineOpen (U i)) (aff' : ∀ j, IsAffineOpen (V j))
    (cov : ∀ x : X, ∃ i, x ∈ U i) (cov' : ∀ x : X, ∃ j, x ∈ V j)
    (L : FrameChange X U U a a) (T : FrameChange X U V a b) (m : ℕ)
    [∀ j, IsNoetherianRing Γ(X, V j)] [∀ j, IsIntegrallyClosed Γ(X, V j)]
    {K : Type} [Field K] [Algebra ℂ K] [Algebra K X.functionField]
    [IsScalarTower ℂ K X.functionField] [FiniteDimensional K X.functionField]
    {d : ℕ} (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (C : Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))
    (A : Submodule ℂ K)
    (den : ∀ j, Γ(X, V j)) (num : ↥A → ∀ j, Γ(X, V j)) (hne : ∀ j, den j ≠ 0)
    (relation : ∀ s j, genericCanonicalPull B C m A s * X.germToFunctionField (V j) (den j) =
      (↑(b j) : X.functionField) ^ m * X.germToFunctionField (V j) (num s j))
    [∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → Algebra ℂ (Localization.AtPrime P)]
    (chart : ∀ s j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      den j ∉ P ∨ Nonempty (BoundaryPrimeChart (Localization.AtPrime P) m
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (den j))
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (num s j)))) :
    ∃ f : ↥A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  exact extend_from_boundary_primes X U V a b hU hV hW aff aff' cov cov' L T m
    (genericCanonicalPull B C m A) (genericCanonicalPull_injective B C m A)
    den num hne relation chart

end Q473Plus.Volume.Cartier
