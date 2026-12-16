import Q473Plus.Volume.AtlasIdentification
import Q473Plus.Volume.TensorExtension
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

local instance boundaryPrimeOverlapExists (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem extend_from_boundary_primes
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
    (den : ∀ j, Γ(X, V j)) (num : A → ∀ j, Γ(X, V j)) (hne : ∀ j, den j ≠ 0)
    (relation : ∀ s j, pull s * X.germToFunctionField (V j) (den j) =
      (↑(b j) : X.functionField) ^ m * X.germToFunctionField (V j) (num s j))
    [∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → Algebra ℂ (Localization.AtPrime P)]
    (chart : ∀ s j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      den j ∉ P ∨ Nonempty (BoundaryPrimeChart (Localization.AtPrime P) m
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (den j))
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (num s j)))) :
    ∃ f : A →ₗ[ℂ] ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m)),
      Function.Injective f := by
  refine extend_tensor_power X U V a b hU hV hW aff aff' cov cov' L T m pull hinj ?_
  intro s j P hp ht
  rcases chart s j P ht with h | existsChart
  · exact ⟨den j, h, num s j, relation s j⟩
  let C := Classical.choice existsChart
  obtain ⟨d, hd, y, hy⟩ := clear_local_denominator P (den j) (num s j) C.dvd
  refine ⟨d, hd, y, ?_⟩
  have hn : X.germToFunctionField (V j) (den j) ≠ 0 := by
    intro h
    exact hne j (X.germToFunctionField_injective (V j) (h.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  calc
    _ = (pull s * X.germToFunctionField (V j) (den j)) * X.germToFunctionField (V j) d := by ring
    _ = (↑(b j) : X.functionField) ^ m * X.germToFunctionField (V j) (d * num s j) := by
      rw [relation, map_mul]; ring
    _ = _ := by rw [hy, map_mul]; ring

end Q473Plus.Volume.Cartier
