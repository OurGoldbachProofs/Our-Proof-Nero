import Q484.Arch.SectionPolynomial

namespace Q484.Readout
open Q484.Arch MvPolynomial

theorem fibreCorrection {σ : Type*} (P Z : MvPolynomial σ ℂ) (M : ℕ) {B R : ℝ}
    (hP : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z Z‖ ≤ R) :
    (P * expPolynomial Z M).totalDegree ≤ P.totalDegree + M * Z.totalDegree ∧
    (∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖eval z (P * expPolynomial Z M)‖ ≤ B * Real.exp R) ∧
    ∀ (z : σ → ℂ) (f : ℂ) (H : ℝ), ‖eval z P - f‖ ≤ H * (1 / 2 : ℝ) ^ M →
      8 * ‖eval z Z‖ ≤ (M : ℝ) →
      ‖eval z (P * expPolynomial Z M) - f * Complex.exp (eval z Z)‖ ≤
        (H * Real.exp ‖eval z Z‖ + 2 * ‖f‖) * (1 / 2 : ℝ) ^ M := by
  refine ⟨sectionPolynomial_totalDegree P Z M, ?_, ?_⟩
  · intro z hz
    rw [map_mul, norm_mul]
    exact mul_le_mul (hP z hz)
      ((expPolynomial_norm_eval z Z M).trans (Real.exp_le_exp.mpr (hZ z hz)))
      (norm_nonneg _) ((norm_nonneg _).trans (hP z hz))
  intro z f H hs hz
  have he : ‖eval z (expPolynomial Z M) - Complex.exp (eval z Z)‖ ≤
      (1 / 2 : ℝ) ^ M * 2 := by
    rw [norm_sub_rev, eval_expPolynomial]
    exact expTaylor_error _ _ hz
  rw [map_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f * eval z (expPolynomial Z M)) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hs (expPolynomial_norm_eval z Z M)
    (norm_nonneg _) ((norm_nonneg _).trans hs))
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end Q484.Readout
