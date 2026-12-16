import Q484.General.MovingJet
import Q484.Smooth.SimplexMass

namespace Q484.PositiveSection
open Q484.Smooth Q484.General MvPolynomial Finset

variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem movingPowerNorm (τ : K →+* ℂ) (A : Matrix I I (MvPolynomial V K))
    (G : Matrix I I K) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ j, ∑ i, simplexMass (MvPolynomial.map τ (A i j)) ≤ b)
    (hg : ∀ i j, ‖τ (G i j)‖ ≤ 1) (n : ℕ) (i j : I) :
    simplexMass (MvPolynomial.map τ ((G.map (C : K →+* MvPolynomial V K) * A ^ n) i j)) ≤ b ^ n := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.mul_one, Matrix.map_apply, MvPolynomial.map_C, pow_zero]
    exact (simplexMass_C _).trans (hg i j)
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, map_sum, pow_succ]
    refine (simplexMass_sum _ _).trans ?_
    calc
      _ ≤ ∑ k, b^n * simplexMass (MvPolynomial.map τ (A k j)) := by
        refine sum_le_sum fun k _ => ?_
        rw [map_mul]
        exact (simplexMass_mul _ _).trans
          (mul_le_mul_of_nonneg_right (ih k) (simplexMass_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ha j) (pow_nonneg hb n)

private theorem movingGeom {b : ℝ} (hb : 0 ≤ b) (T : ℕ) :
    ∑ n ∈ range T, b^n ≤ (1+b)^T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ', pow_succ (1+b), pow_zero]
    simp only [pow_succ, ← sum_mul]
    have h := mul_le_mul_of_nonneg_right ih hb
    have hp : 1 ≤ (1+b)^T := one_le_pow₀ (by linarith)
    linarith

theorem movingSeriesNorm (τ : K →+* ℂ) (T : ℕ) (A : Matrix I I (MvPolynomial V K))
    (G : Matrix I I K) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ j, ∑ i, simplexMass (MvPolynomial.map τ (A i j)) ≤ b)
    (hg : ∀ i j, ‖τ (G i j)‖ ≤ 1) (i j : I) :
    simplexMass (MvPolynomial.map τ ((G.map (C : K →+* MvPolynomial V K) * movingSeries T A) i j)) ≤ (1+b)^T := by
  simp only [movingSeries, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum]
  refine (simplexMass_sum _ _).trans (le_trans ?_ (movingGeom hb T))
  refine sum_le_sum fun n _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_inv₀, map_natCast]
  have h : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  have hc : simplexMass (C ((n.factorial : ℂ)⁻¹) : MvPolynomial V ℂ) ≤ 1 := by
    refine (simplexMass_C _).trans ?_
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ h
  exact (simplexMass_mul _ _).trans ((mul_le_of_le_one_left (simplexMass_nonneg _) hc).trans
    (movingPowerNorm τ A G hb ha hg n i j))

end Q484.PositiveSection
