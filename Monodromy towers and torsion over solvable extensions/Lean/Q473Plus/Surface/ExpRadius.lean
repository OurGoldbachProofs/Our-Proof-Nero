import Mathlib

namespace Q473Plus.Surface
open NormedSpace Filter
open scoped NNReal ENNReal

theorem padic_exp_radius (p : ℕ) [Fact p.Prime] (A : Type*) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] : 0 < (expSeries ℚ_[p] A).radius := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hz : (p : ℝ) ≠ 0 := by linarith
  let r : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑r by exact_mod_cast hr)
    ((expSeries ℚ_[p] A).le_radius_of_eventually_le 1 ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^n := by
    rw [norm_inv,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
      Padic.valuation_natCast,zpow_neg,zpow_natCast,inv_inv]
    exact pow_le_pow_right₀ hp' (multiplicity_factorial_le p n)
  have b : ‖expSeries ℚ_[p] A n‖ ≤ (p : ℝ)^n := by
    rw [expSeries]
    refine (norm_smul_le ((n.factorial : ℚ_[p])⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n A)).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hn)).trans h
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (r : ℝ)^n)).trans ?_
  simp [r,hz]

end Q473Plus.Surface



