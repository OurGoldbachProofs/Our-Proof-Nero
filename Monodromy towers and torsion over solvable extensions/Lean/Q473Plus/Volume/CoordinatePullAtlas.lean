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

local instance coordinateAtlasOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_from_coordinate_pullbacks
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
    (chart : ∀ t j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      (∏ i ∈ s j, y j i) ^ m ∉ P ∨ Nonempty (BoundaryPrimeChart (Localization.AtPrime P) m
        (algebraMap Γ(X, V j) (Localization.AtPrime P) ((∏ i ∈ s j, y j i) ^ m))
        (algebraMap Γ(X, V j) (Localization.AtPrime P) ((targetBasis j).det (fun i => KaehlerDifferential.D ℂ Γ(X, V j) (y j i)) ^ m * localValue t j)))) :
    ∃ f : ↥A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  letI : ∀ j, IsScalarTower ℂ Γ(X, V j) X.functionField :=
    fun j => affine_generic_tower X (V j) (hV j)
  letI : ∀ j, Algebra.FormallyEtale Γ(X, V j) X.functionField :=
    fun j => affine_generic_etale X (V j) (aff' j)
  refine extend_from_source_coordinates X U V a b hU hV hW aff aff' cov cov' L T m B C A
    (fun j => (∏ i ∈ s j, y j i) ^ m)
    (fun t j => (targetBasis j).det
      (fun i => KaehlerDifferential.D ℂ Γ(X, V j) (y j i)) ^ m * localValue t j)
    ?_ sourceBasis (fun j => localBasisAtGenericPoint X.functionField (targetBasis j))
    frame (fun j => (∏ i ∈ s j, x j i) ^ m) value source ?_ ?_ chart
  · intro j
    apply pow_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    have he := coordinateDerivation_self (sourceBasis j) (x j) (dx j) i
    have hx : x j i = 0 := by
      apply (algebraMap K X.functionField).injective
      rw [← xy j i, hi, map_zero, map_zero]
    rw [hx, map_zero] at he
    exact zero_ne_one he
  · intro j
    exact denominator_germ (x j) (y j) (xy j) (s j) m
  · intro t j
    exact numerator_germ (sourceBasis j) (targetBasis j) (x j) (y j)
      (dx j) (xy j) m (localValue t j) (value t j) (hv t j)

end Q473Plus.Volume.Cartier
