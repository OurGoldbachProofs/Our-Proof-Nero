import LebBase
import LebRecipFirstFilter
import LebRecipFirstKernel
import LebRecipFirstSquare
open Real MeasureTheory Filter
namespace Leb

theorem wave_error {N : ℕ} (hN : 0 < N) (α θ : ℝ) {ρ : ℝ}
    (hr : 0 < ρ) (hr1 : ρ < 1) {f : ℝ → ℝ} (hf : Continuous f)
    (low : ∀ k : ℤ, |k| < 2 * (N:ℤ) → (∫ s in (-π)..π,
      (((wave N α s - 4 / π * cos (N*s+α)) * f s:ℝ):ℂ) * Complex.exp (Complex.I * k * s)) = 0) :
    |∫ s in (-π)..π, poisson ρ (θ-s) * (wave N α s - 4 / π * cos (N*s+α)) * f s| ≤
      6*ρ^(2*N)/(1-ρ)*(∫ s in (-π)..π, |f s|) := by
  refine filter_error hN θ hr hr1 hf (fun s => wave N α s - 4 / π * cos (N*s+α)) ?_ ?_ low
    (fun D s => poisson_trunc_error ρ hr hr1 D s θ)
  · exact (wave_integrable N α _ _).sub
      ((show Continuous (fun s : ℝ => 4 / π * cos (N*s+α)) by fun_prop).intervalIntegrable _ _)
  · intro s
    have a : |wave N α s| ≤ 1 := by
      unfold wave
      rcases Real.sign_apply_eq (Real.cos (N*s+α)) with h|h|h <;> simp [h]
    have b : |4 / π| ≤ (2:ℝ) := by
      rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]
      linarith [Real.pi_gt_three]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul b (Real.abs_cos_le_one (N*s+α)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
#print axioms wave_error
end Leb
