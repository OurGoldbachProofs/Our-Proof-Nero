import LebNearPhaseBound
import LebNearPhaseLog
namespace Leb
theorem phase_raw {A L : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ L) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z) (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0)
    (bound : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ A * L / (1-‖z‖)^2 ∧ ‖(f z)⁻¹‖ ≤ A * L / (1-‖z‖)^2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖logDeriv f z‖ ≤ 8 * (Real.log (4*A) + Real.log L + 2*Real.log (1/(1-‖z‖))) / (1-‖z‖) := by
  have sub : ∀ w ∈ Metric.ball z ((1-‖z‖)/2), ‖w‖ < 1 := by
    intro w hw
    have d := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at d
    linarith [norm_sub_norm_le w z]
  refine (logDeriv_bound (z := z) (r := (1-‖z‖)/2) (F := f) (by linarith)
    (fun w hw => (hf w (sub w hw)).differentiableWithinAt)
    (fun w hw => nz w (sub w hw)) (fun _ hw => phase_log_est ha hl nz bound hz hw)).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

theorem phase_diff {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z) (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0) :
    DifferentiableOn ℂ (logDeriv f) (Metric.ball 0 (3/4)) := by
  have sub : ∀ w ∈ Metric.ball (0:ℂ) (3/4), ‖w‖ < 1 := by
    intro w hw
    linarith [mem_ball_zero_iff.mp hw]
  have d : DifferentiableOn ℂ f (Metric.ball 0 (3/4)) :=
    fun w hw => (hf w (sub w hw)).differentiableWithinAt
  exact (d.deriv Metric.isOpen_ball).div d (fun w hw => nz w (sub w hw))
#print axioms phase_raw
#print axioms phase_diff
end Leb
