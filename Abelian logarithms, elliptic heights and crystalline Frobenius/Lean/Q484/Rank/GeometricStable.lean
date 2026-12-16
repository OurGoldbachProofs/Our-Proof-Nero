import Q484.Rank.GeometricEnds
import Q484.Rank.BaseConjugation
import Q484.Rank.ProjectionOrbit

namespace Q484.Rank
open Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj

theorem geometric_end_stable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (σ : K ≃ₐ[ℚ] K) (s : AddMonoid.End (A.pointsOver K))
    (hs : s ∈ geometricEndomorphisms A K) :
    conjugateAdd σ s ∈ geometricEndomorphisms A K := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨restrictPoints A.variety (baseConjugation A K σ) u, fun x => ?_⟩
  change σ • s (σ⁻¹ • x) = _
  rw [hu]
  change Additive.ofMul (galoisArrow σ ≫ baseSection A K (σ⁻¹ • x) ≫ u.toMul) =
    Additive.ofMul (baseSection A K x ≫ baseConjugation A K σ ≫ u.toMul)
  rw [← Category.assoc, baseSection_conjugation, Category.assoc]

end Q484.Rank
