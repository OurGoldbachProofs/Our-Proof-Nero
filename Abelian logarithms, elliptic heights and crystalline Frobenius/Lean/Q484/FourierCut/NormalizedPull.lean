import Q484.FourierCut.Normalized
import Q484.Tubes.ProjectivePull
import Mathlib

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Main Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart

attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n : ℕ} {K : Type} [Field K]
variable [Algebra K ℂ] {A : AbelianVariety K}

/-- One normalization per landing point works for every pulled-back chart. -/
theorem normalized_projective_pull (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin n) K) :
    ∃ x : fieldRows E.total ℂ → Fin n → ℂ,
      (∀ p, Normalized (projectPoint E e p) (x p)) ∧
      (∀ p, ∃ j, x p j = 1 ∧ inChart (projectPoint E e p) j ∧
        1 / Real.sqrt (n : ℝ) ≤ projectiveNorm (projectPoint E e p) j) ∧
      ∀ j, ∃ (U : (ambientBase E.total ℂ).left.Opens)
        (z : Fin n → Γ((ambientBase E.total ℂ).left,U)),
        (∀ p : fieldRows E.total ℂ, pointSupport _ (ambientBasePoint p.toMul) ∈ U ↔
          inChart (projectPoint E e p) j) ∧
        ∀ (p : fieldRows E.total ℂ) (δ : ℝ), 0 < δ →
          δ ≤ projectiveNorm (projectPoint E e p) j →
          δ ≤ ‖x p j‖ ∧ ∃ hp : pointSupport _ (ambientBasePoint p.toMul) ∈ U, ∀ i,
            sectionValue U (z i) (ambientBasePoint p.toMul).left hp = x p i / x p j ∧
            ‖sectionValue U (z i) (ambientBasePoint p.toMul).left hp‖ ≤ δ⁻¹ := by
  choose x hx using fun p => normalized_exists (projectPoint E e p)
  refine ⟨x, hx, fun p => normalized_pivot (hx p), fun j => ?_⟩
  obtain ⟨U, z, hm, he⟩ := projective_pull E e j
  refine ⟨U, z, hm, ?_⟩
  intro p δ hδ hl
  obtain ⟨hb, hj, hc⟩ := normalized_denominator (hx p) j hδ hl
  refine ⟨hb, (hm p).mpr hj, fun i => ?_⟩
  rw [he p _ hj i]
  exact hc i

end Q484.FourierCut

