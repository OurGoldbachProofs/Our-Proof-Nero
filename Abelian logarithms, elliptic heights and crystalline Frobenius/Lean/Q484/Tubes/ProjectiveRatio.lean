import Q484.Tubes.ProjectiveNorm

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.Tubes
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {K : Type} [Field K] (y : Spec (.of ℂ) ⟶ space ι K)

theorem affineCoord_norm_mul_projectiveNorm (j : ι) (hj : inChart y j) (i : ι) :
    ‖affineCoord y j hj i‖ * projectiveNorm y j = projectiveNorm y i := by
  rw [projectiveNorm_eq y j j hj, projectiveNorm_eq y i j hj,
    affineCoord_self, norm_one, ← mul_div_assoc, mul_one]

theorem affineCoord_norm_le (j : ι) (hj : inChart y j) {ε : ℝ}
    (hε : 0 < ε) (h : ε ≤ projectiveNorm y j) (i : ι) :
    ‖affineCoord y j hj i‖ ≤ 1 / ε := by
  apply (le_div_iff₀ hε).mpr
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    ((affineCoord_norm_mul_projectiveNorm y j hj i).trans_le (projectiveNorm_le_one y i))

theorem projectiveNorm_chart_bound (j : ι) {ε : ℝ}
    (hε : 0 < ε) (h : ε ≤ projectiveNorm y j) :
    ∃ hj : inChart y j, ∀ i, ‖affineCoord y j hj i‖ ≤ 1 / ε := by
  have hj := (projectiveNorm_pos y j).mp (hε.trans_le h)
  exact ⟨hj, affineCoord_norm_le y j hj hε h⟩

end Q484.Tubes
