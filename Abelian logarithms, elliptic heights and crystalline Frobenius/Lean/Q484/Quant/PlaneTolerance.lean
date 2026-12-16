import Q484.Quant.DiscTolerance
import Q484.Upper.NodePlane
import Q484.Spectral.GeometricCost

namespace Q484.Quant
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open Q484.Spectral Q484.Upper Q484.MovingCompare Real
theorem disc_square_budget {U delta : ℝ} (hu : 8 ≤ U) (hd : delta ≤ U^2) :
    1 + delta * (log 3 / log 2) + U^2 <
      U^100 * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) / 2 := by
  have h1 : 1 ≤ U := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hr : log 3 / log 2 ≤ 2 := by
    apply (div_le_iff₀ h2).mpr
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hl := mul_le_mul hd hr (div_nonneg (Real.log_nonneg (by norm_num)) h2.le)
    (sq_nonneg _)
  apply lt_of_lt_of_le _ (pathSaving U (U^100) _ h1 le_rfl rfl)
  have h4 : 64 * U^2 ≤ U^60 := by
    calc
      _ ≤ U^2 * U^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg U)
      _ = U^(2+2 : ℕ) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  nlinarith only [h4, hl, hu, sq_nonneg (U-1)]

theorem plane_tolerance {J : Type} [Fintype J] {s d t L m q : ℕ}
    {U C H W P threshold : ℝ} (plane : NodePlane J s d t L U C H)
    (cost : CostProfile U W q P threshold) (hm : (m:ℝ) ≤ W) (hd : 0 < d)
    (ht : 0 < t) :
    DiscTolerance m q s d t (planeValue plane.φ plane.a (identityPower s d t) / t)
      plane.diam ((2:ℝ)^(-(U^350))) (4*U^102) := by
  apply disc_tolerance_of_profile cost hm hd
  have hp : (t:ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  dsimp only
  rw [mul_div_cancel₀ _ hp]
  exact plane.size

end Q484.Quant

