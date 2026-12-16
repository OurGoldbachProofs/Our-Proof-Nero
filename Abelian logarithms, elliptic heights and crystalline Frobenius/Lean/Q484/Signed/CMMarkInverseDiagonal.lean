import Mathlib

namespace Q484.Signed

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem cm_mark_inverse_diagonal {A R : ℝ} {c z : K} (hA : 1 ≤ A)
    (hR : R * A ≤ 1) (hc : c ≠ 0) (hsmall : ‖c‖ ≤ R * (1/2))
    (hz : ‖z‖ ≤ A) : z - c⁻¹ ≠ 0 ∧ ‖(z - c⁻¹)⁻¹‖ ≤ 1 := by
  have hlt : A < ‖c⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ (by linarith) (norm_pos_iff.mpr hc)]
    rw [← one_div, lt_div_iff₀ (by linarith : 0 < A)]
    exact (mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hA)).trans_lt (by linarith)
  have hv := IsUltrametricDist.norm_add_le_max (c⁻¹-z) z
  rw [sub_add_cancel, norm_sub_rev] at hv
  have hle : ‖c⁻¹‖ ≤ ‖z - c⁻¹‖ :=
    (le_max_iff.mp hv).resolve_right (not_le.mpr (hz.trans_lt hlt))
  have hpos := (hA.trans hlt.le).trans hle
  refine ⟨norm_pos_iff.mp (zero_lt_one.trans_le hpos), ?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hpos

end Q484.Signed
