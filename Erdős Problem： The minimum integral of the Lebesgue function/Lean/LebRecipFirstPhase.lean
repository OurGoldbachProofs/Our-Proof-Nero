import LebRecipFirstAnalytic
import LebRecipFirstPolynomial
import LebRecipFirstResidue
import LebRecipFirstError
import LebRecipBasic
import LebBase
open Real MeasureTheory
open scoped Real
namespace Leb

theorem first_phase (z : ℂ) : ∃ α : ℝ, (cis α * z).re = ‖z‖ := by
  refine ⟨-z.arg,?_⟩
  have he : cis (-z.arg) * z = (‖z‖ : ℂ) := by
    calc
      _ = cis (-z.arg) * ((‖z‖ : ℂ) * cis z.arg) := by
        rw [show (‖z‖ : ℂ) * cis z.arg = z from Complex.norm_mul_exp_arg_mul_I z]
      _ = _ := by
        rw [mul_left_comm]
        simp [cis, ← Complex.exp_add]
  rw [he,Complex.ofReal_re]

theorem first_harmonic {N : ℕ} {f : ℝ → ℝ} (P : Polynomial ℂ)
    (he : ∀ s : ℝ, P.eval (cis s) = cis (N*s) * f s)
    {ρ : ℝ} (θ α : ℝ)
    (hc : Continuous (fun s => poisson ρ (θ-s)))
    (eval : (∫ s in -π..π, (poisson ρ (θ-s):ℂ) * P.eval (cis s)) =
      2 * π * P.eval (ρ * cis θ)) :
    (∫ s in -π..π, poisson ρ (θ-s) * Real.cos (N*s+α) * f s) =
      2 * π * (cis α * P.eval (ρ * cis θ)).re := by
  have hi : IntervalIntegrable (fun s => cis α * ((poisson ρ (θ-s):ℂ) * P.eval (cis s))) volume (-π) π := by
    apply Continuous.intervalIntegrable
    unfold cis
    exact continuous_const.mul ((Complex.continuous_ofReal.comp hc).mul
      (P.continuous.comp (by fun_prop)))
  have eq := Complex.reCLM.intervalIntegral_comp_comm hi
  simp only [Complex.reCLM_apply,intervalIntegral.integral_const_mul,eval] at eq
  rw [show 2 * π * (cis α * P.eval (ρ * cis θ)).re =
      (cis α * (2 * π * P.eval (ρ * cis θ))).re by simp [Complex.mul_re,Complex.mul_im];ring,← eq]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [he]
  have add : cis (N*s+α) = cis (N*s) * cis α := by simp [cis,add_mul,Complex.exp_add]
  have re : (cis (N*s+α)).re = Real.cos (N*s+α) := by unfold cis; rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]; simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  rw [← re,add]
  simp [Complex.mul_re,Complex.mul_im]
  ring
theorem first_lower {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : Continuous f)
    (P : Polynomial ℂ) (hd : P.natDegree ≤ 2*N)
    (he : ∀ s : ℝ, P.eval (cis s) = cis (N*s) * f s)
    {ρ : ℝ} (hr : 0 < ρ) (ht : ρ < 1) (θ : ℝ) :
    8 * ‖P.eval (ρ * cis θ)‖ - 6*ρ^(2*N)/(1-ρ)*(∫ s in (-π)..π, |f s|) ≤
    ∫ s in -π..π, poisson ρ (θ-s) * |f s| := by
  obtain ⟨α,e⟩ := first_phase (P.eval (ρ * cis θ))
  have hc : Continuous (fun s => poisson ρ (θ-s)) :=
    (continuous_poisson hr ht).comp (continuous_const.sub continuous_id)
  have main := first_harmonic P he θ α hc (poisson_eval hr ht θ P)
  rw [e] at main
  have hw := wave_integrable N α (-π) π
  have hz := wave_error hN α θ hr ht hf (wave_polynomial f _ P hd
    (fun s => by simpa [cis] using he s)
    (hw.sub ((show Continuous (fun s : ℝ => 4/π*cos (N*s+α)) by fun_prop).intervalIntegrable _ _))
    (wave_residue hN α))
  have hi : IntervalIntegrable (fun s => poisson ρ (θ-s) * wave N α s * f s) volume (-π) π :=
    (hw.continuousOn_mul hc.continuousOn).mul_continuousOn hf.continuousOn
  have hi' : Continuous (fun s => 4/π * (poisson ρ (θ-s) * cos (N*s+α) * f s)) := by
    exact continuous_const.mul ((hc.mul (by fun_prop)).mul hf)
  have bound : (∫ s in -π..π, poisson ρ (θ-s) * wave N α s * f s) ≤
      ∫ s in -π..π, poisson ρ (θ-s) * |f s| := by
    apply intervalIntegral.integral_mono (by linarith [pi_pos]) hi ((hc.mul hf.abs).intervalIntegrable _ _)
    intro s
    dsimp only
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (poisson_nonneg hr ht _)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    unfold wave
    rcases Real.sign_apply_eq (Real.cos (N*s+α)) with h|h|h <;> simp [h]
  simp_rw [show ∀ s : ℝ, poisson ρ (θ-s) * (wave N α s - 4/π * cos (N*s+α)) * f s =
      poisson ρ (θ-s) * wave N α s * f s - 4/π * (poisson ρ (θ-s) * cos (N*s+α) * f s) by intro s; ring] at hz
  rw [intervalIntegral.integral_sub hi (hi'.intervalIntegrable _ _),intervalIntegral.integral_const_mul,main,
    show ∀ y : ℝ, 4 / π * (2 * π * y) = 8*y by intro y; field_simp; ring] at hz
  linarith [(abs_le.mp hz).1]
#print axioms first_lower
end Leb
