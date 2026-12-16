import Q473Plus.Volume.AtlasIdentification
import Q473Plus.Volume.HartogsAtlas
import Q473Plus.Volume.TensorFrames
import Q473Plus.Volume.CanonicalOverlaps

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]

local instance tensorOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_tensor_power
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
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (pull : A →ₗ[ℂ] X.functionField) (hinj : Function.Injective pull)
    (reg : ∀ s : A, ∀ j, ∀ P : Ideal Γ(X, V j), P.IsPrime → P.height ≤ 1 →
      ∃ d ∉ P, ∃ y : Γ(X, V j), pull s * X.germToFunctionField (V j) d =
        (↑(b j) : X.functionField) ^ m * X.germToFunctionField (V j) y) :
    ∃ f : A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  refine extend_to_atlas X U V (fun i => a i ^ m) (fun j => b j ^ m) hU hV hW
    aff aff' cov cov' (fun p => (L.power m).unit p.1 p.2)
    (fun p => (L.power m).change p.1 p.2 (overlap_nonempty X _ _))
    (T.power m).unit (T.power m).change pull hinj ?_
  intro s j P hp ht
  simpa using reg s j P hp ht

end Q473Plus.Volume.Cartier
