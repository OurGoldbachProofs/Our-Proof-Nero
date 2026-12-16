import Q473Plus.Volume.CoordinatePullAtlas
import Q473Plus.Volume.PrimeRayData
import Q473Plus.Volume.NumeratorGerm
import Q473Plus.Volume.AffineEtale
import Q473Plus.Volume.PulledNonzero
import Q473Plus.Volume.SourceCanonicalAtlas
import Q473Plus.Volume.GenericCanonicalAtlas
import Q473Plus.Volume.GenericBasisChange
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

local instance primeAtlasOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_from_prime_rays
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
    (sourceBasis : J → Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (targetBasis : ∀ j, Module.Basis (Fin d) Γ(X, V j) (KaehlerDifferential ℂ Γ(X, V j)))
    (frame : ∀ j, (↑(b j) : X.functionField) = C.det
      (affineGenericBasis X (V j) (aff' j) (hV j) (targetBasis j)))
    (x : J → Fin d → K) (y : ∀ j, Fin d → Γ(X, V j)) (s : J → Finset (Fin d))
    (dx : ∀ j i, KaehlerDifferential.D ℂ K (x j i) = sourceBasis j i)
    (xy : ∀ j i, algebraMap Γ(X, V j) X.functionField (y j i) = algebraMap K X.functionField (x j i))
    (value : ↥A → J → K) (localValue : ↥A → ∀ j, Γ(X, V j))
    (source : ∀ t : ↥A, ∀ j, t.val * (∏ i ∈ s j, x j i) ^ m =
      B.det (sourceBasis j) ^ m * value t j)
    (hv : ∀ t j, algebraMap Γ(X, V j) X.functionField (localValue t j) =
      algebraMap K X.functionField (value t j))
    [∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → Algebra ℂ (Localization.AtPrime P)]
    (scalars : ∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → ∀ c : ℂ,
      algebraMap ℂ (Localization.AtPrime P) c =
        algebraMap Γ(X, V j) (Localization.AtPrime P) (algebraMap ℂ Γ(X, V j) c))
    {ι : Type} {ε : ℚ} (hε : 0 ≤ ε)
    (rays : ∀ t j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      (∏ i ∈ s j, y j i) ^ m ∈ P →
      Nonempty (PrimeRayData (Localization.AtPrime P) ι d m ε
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (localValue t j)))) :
    ∃ f : ↥A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  refine extend_from_coordinate_pullbacks X U V a b hU hV hW aff aff' cov cov' L T m B C A
    sourceBasis targetBasis frame x y s dx xy value localValue source hv ?_
  intro t j P hp ht
  by_cases h : (∏ i ∈ s j, y j i) ^ m ∈ P
  · right
    obtain ⟨E⟩ := rays t j P ht h
    have tower :=
      IsScalarTower.of_algebraMap_eq (scalars j P)
    exact prime_ray_boundary hε (targetBasis j) (y j) (sourceBasis j) (x j) (dx j)
      (xy j) (s j) (localValue t j) P tower E
  · exact Or.inl h

end Q473Plus.Volume.Cartier
