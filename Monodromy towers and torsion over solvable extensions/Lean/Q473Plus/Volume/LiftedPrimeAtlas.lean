import Q473Plus.Volume.PrimeRayCenter
import Q473Plus.Volume.PrimeRayAtlas
import Q473Plus.Volume.LiftedPole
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

local instance liftedAtlasOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_from_lifted_frames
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
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    [Algebra Z.functionField X.functionField] [IsScalarTower ℂ Z.functionField X.functionField]
    [FiniteDimensional Z.functionField X.functionField]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    {K : Type} [Field K] [Algebra ℂ K] [Algebra K Z.functionField]
    [IsScalarTower ℂ K Z.functionField] [FiniteDimensional K Z.functionField]
    {d : ℕ} (B : Module.Basis (Fin d) Z.functionField (KaehlerDifferential ℂ Z.functionField))
    (C : Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))
    (A : Submodule ℂ Z.functionField)
    (sourceBasis : J → Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (targetBasis : ∀ j, Module.Basis (Fin d) Γ(X, V j) (KaehlerDifferential ℂ Γ(X, V j)))
    (frame : ∀ j, (↑(b j) : X.functionField) = C.det
      (affineGenericBasis X (V j) (aff' j) (hV j) (targetBasis j)))
    (x : J → Fin d → K) (y : ∀ j, Fin d → Γ(X, V j)) (s : J → Finset (Fin d))
    (dx : ∀ j i, KaehlerDifferential.D ℂ K (x j i) = sourceBasis j i)
    (xy : ∀ j i, algebraMap Γ(X, V j) X.functionField (y j i) =
      algebraMap Z.functionField X.functionField (algebraMap K Z.functionField (x j i)))
    (fixed : J → Z.functionFieldˣ)
    (membership : A ≤ ⨅ j, LinearMap.range (genericSection Z W
      (sourcePoleFrame Z B (fun k => pulledDifferentialBasis Z.functionField (sourceBasis k))
        m (pulledPole Z sourceBasis m x dx s) fixed) j (hZ j)))
    (pull : ∀ j, Γ(Z, W j) →+* Γ(X, V j))
    (hpull : ∀ j r, algebraMap Γ(X, V j) X.functionField (pull j r) =
      algebraMap Z.functionField X.functionField (Z.germToFunctionField (W j) r))
    (factor : ∀ j, Γ(X, V j))
    (hfactor : ∀ j, algebraMap Γ(X, V j) X.functionField (factor j) =
      algebraMap Z.functionField X.functionField (fixed j))
    [∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → Algebra ℂ (Localization.AtPrime P)]
    (scalars : ∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → ∀ c : ℂ,
      algebraMap ℂ (Localization.AtPrime P) c =
        algebraMap Γ(X, V j) (Localization.AtPrime P) (algebraMap ℂ Γ(X, V j) c))
    {ι : Type} {ε : ℚ} (hε : 0 ≤ ε)
    (equations : ι → ∀ j, Γ(Z, W j))
    (vanish : ∀ t : ↥A, ∀ j (r : Γ(Z, W j)),
      t.val * (∏ i ∈ s j, algebraMap K Z.functionField (x j i)) ^ m =
        B.det (pulledDifferentialBasis Z.functionField (sourceBasis j)) ^ m *
          ((fixed j : Z.functionField) * Z.germToFunctionField (W j) r) →
      ∀ i, equations i j ^ m ∣ r)
    (centers : ∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      (∏ i ∈ s j, y j i) ^ m ∈ P →
      Nonempty (PrimeRayCenter ((algebraMap Γ(X, V j) (Localization.AtPrime P)).comp (pull j))
        ι d m ε (fun i => equations i j)
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (factor j)))) :
    ∃ f : ↥A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  obtain ⟨coeff, hc⟩ := source_coefficients_from_frames Z W B sourceBasis m fixed x dx s hZ A membership
  refine extend_from_prime_rays (ι := ι) X U V a b hU hV hW aff aff' cov cov' L T m B C A
    (fun j => pulledDifferentialBasis Z.functionField (sourceBasis j)) targetBasis frame
    (fun j i => algebraMap K Z.functionField (x j i)) y s
    (fun j i => (pulled_coordinate_basis (L := Z.functionField) (sourceBasis j) (x j) (dx j) i).symm)
    xy (fun t j => (fixed j : Z.functionField) * Z.germToFunctionField (W j) (coeff t j))
    (fun t j => factor j * pull j (coeff t j)) hc ?_ scalars hε ?_
  · intro t j
    rw [map_mul, hfactor, hpull, map_mul]
  · intro t j P hp ht h
    obtain ⟨E⟩ := centers j P ht h
    rw [map_mul]
    exact ⟨E.sectionData (coeff t j) (vanish t j (coeff t j) (hc t j))⟩

end Q473Plus.Volume.Cartier
