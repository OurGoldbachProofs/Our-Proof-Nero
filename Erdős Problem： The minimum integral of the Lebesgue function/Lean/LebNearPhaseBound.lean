import LebNearPhaseWeight
open Real Filter
namespace Leb
theorem phase_log_est {A L : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ L)
    {f : ℂ → ℂ} (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0)
    (bound : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ A * L / (1-‖z‖)^2 ∧ ‖(f z)⁻¹‖ ≤ A * L / (1-‖z‖)^2)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : w ∈ Metric.ball z ((1-‖z‖)/2)) :
    |Real.log ‖f w‖| ≤ Real.log (4*A) + Real.log L + 2*Real.log (1/(1-‖z‖)) := by
  have d := Metric.mem_ball.mp hw
  rw [dist_eq_norm] at d
  have tr := norm_sub_norm_le w z
  have t : ‖w‖ < 1 := by linarith
  have p : 0 < A := by linarith
  have q : 0 < L := by linarith
  have v : 0 < 1-‖z‖ := by linarith
  have u : 0 < 1-‖w‖ := by linarith
  have s : (1-‖z‖)^2 ≤ 4 * (1-‖w‖)^2 := by
    nlinarith [sq_le_sq₀ v.le (show 0 ≤ 2 * (1-‖w‖) by positivity) |>.mpr (by linarith)]
  have H : Real.log (A * L / (1-‖w‖)^2) ≤ Real.log (4*A) + Real.log L + 2*Real.log (1/(1-‖z‖)) := by
    rw [← Real.log_mul (by positivity) q.ne', ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left s (show 0 ≤ A*L by positivity)]
  have h := norm_pos_iff.mpr (nz w t)
  refine abs_le.mpr ⟨?_,(Real.log_le_log h (bound w t).1).trans H⟩
  have K := (Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero (nz w t))) (bound w t).2).trans H
  rw [norm_inv,Real.log_inv] at K
  linarith

theorem phase_log_sqrt {L : ℝ} (hl : 1 ≤ L) : Real.log L ≤ 2 * Real.sqrt L := by
  have p : 0 < L := by linarith
  have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
  rw [Real.log_sqrt p.le] at H
  linarith
end Leb
