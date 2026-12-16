import Mathlib

namespace Q484.Local

open Matrix

variable {K J : Type*} [NormedField K] [Fintype J] [DecidableEq J]

/-- Lines 1000–1005. For each restricted column b, maximality is needed
only for the determinants obtained by replacing one column of M. -/
theorem maximalMinorSolution (M : Matrix J J K) (b : J → K)
    (hdet : M.det ≠ 0)
    (hmax : ∀ j, ‖(M.updateCol j b).det‖ ≤ ‖M.det‖) :
    M *ᵥ (M⁻¹ *ᵥ b) = b ∧
    ∀ j, (M⁻¹ *ᵥ b) j = (M.updateCol j b).det / M.det ∧
      ‖(M⁻¹ *ᵥ b) j‖ ≤ 1 := by
  have hs : M *ᵥ (M⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hc : M.cramer b = M.det • (M⁻¹ *ᵥ b) := by
    rw [Matrix.cramer_eq_adjugate_mulVec]
    conv_lhs => rw [← hs]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨hs, fun j => ?_⟩
  have hj := congrFun hc j
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hr : (M⁻¹ *ᵥ b) j = (M.updateCol j b).det / M.det := by
    rw [eq_div_iff hdet, mul_comm, hj]
  refine ⟨hr, ?_⟩
  rw [hr, norm_div, div_le_iff₀ (norm_pos_iff.mpr hdet), one_mul]
  exact hmax j

end Q484.Local
