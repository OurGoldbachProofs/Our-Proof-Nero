import Q484.Smooth.JetDescent

namespace Q484.Smooth

open Finset

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem jetPower_colNorm (τ : K →+* ℂ) (A G : Matrix I I K) {b : ℝ}
    (hb : 0 ≤ b) (ha : ∀ j, ∑ i, ‖τ (A i j)‖ ≤ b)
    (hg : ∀ i j, ‖τ (G i j)‖ ≤ 1) (n : ℕ) (i j : I) :
    ‖τ ((G * A^n) i j)‖ ≤ b^n := by
  induction n generalizing j with
  | zero => simpa using hg i j
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, map_sum, pow_succ]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k, b^n * ‖τ (A k j)‖ := by
        refine sum_le_sum fun k _ => ?_
        rw [map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (ih k) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ha j) (pow_nonneg hb n)

private lemma jetGeom_le {b : ℝ} (hb : 0 ≤ b) (T : ℕ) :
    ∑ n ∈ range T, b^n ≤ (1+b)^T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ', pow_succ (1+b), pow_zero]
    simp only [pow_succ, ← sum_mul]
    have h := mul_le_mul_of_nonneg_right ih hb
    have hp : 1 ≤ (1+b)^T := one_le_pow₀ (by linarith)
    linarith

theorem jetSeriesK_norm (τ : K →+* ℂ) (T : ℕ) (A G : Matrix I I K) {b : ℝ}
    (hb : 0 ≤ b) (ha : ∀ j, ∑ i, ‖τ (A i j)‖ ≤ b)
    (hg : ∀ i j, ‖τ (G i j)‖ ≤ 1) (i j : I) :
    ‖τ ((G * jetSeriesK T A) i j)‖ ≤ (1+b)^T := by
  simp only [jetSeriesK, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (jetGeom_le hb T))
  refine sum_le_sum fun n _ => ?_
  rw [map_mul, norm_mul, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  have h : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)).trans
    (jetPower_colNorm τ A G hb ha hg n i j)

end Q484.Smooth

