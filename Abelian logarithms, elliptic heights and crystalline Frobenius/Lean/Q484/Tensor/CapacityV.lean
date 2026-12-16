import Q484.Scales.Absorption
import Q484.Scales.CoordinateWave

namespace Q484.Tensor
open Q484.Scales Q484.Smooth Filter Real

theorem capacityV {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let U := auxU k (seq j)
      let V := U * ((waveIndices (gridY (seq j))).card + 1)
      log (V : ℝ) ≤ ε * log (deg j : ℝ) ∧ log (U : ℝ) ≤ ε * log (deg j : ℝ) := by
  filter_upwards [scale.absorb k 3 1 1 hε,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (U_pos k), scale.D_top.eventually (eventually_gt_atTop 0)]
    with j h hr hu hd
  intro U V
  have hR : 1 ≤ smoothR (seq j) := hr
  have hU : 0 < U := hu
  have hUV : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hV : 0 < V := hU.trans_le hUV
  have hv : (V : ℝ) ≤ (deg j : ℝ)^ε := by
    rw [Real.rpow_one, Real.rpow_one] at h
    refine le_trans ?_ h
    rw [mul_comm (3 : ℝ), mul_assoc]
    unfold V
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [coordinate_grid_wave_card (seq j) hR]
  have hl := log_le_log (Nat.cast_pos.mpr hV) hv
  rw [Real.log_rpow (Nat.cast_pos.mpr hd)] at hl
  exact ⟨hl, (log_le_log (Nat.cast_pos.mpr hU) (Nat.cast_le.mpr hUV)).trans hl⟩

end Q484.Tensor
