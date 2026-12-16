import Q484.Signed.SigmaEvaluation

namespace Q484.Signed
open PowerSeries

variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NormedField L]
  [CharZero L] [NormedAlgebra ℚ_[p] L]

private theorem sigma_factorial_norm (n : ℕ) :
    ‖(n.factorial : L)⁻¹‖ ≤ (p : ℝ) ^ n := by
  have he : ‖(n.factorial : L)‖ = ‖(n.factorial : ℚ_[p])‖ := by
    simpa only [map_natCast] using
      (norm_algebraMap' L (n.factorial : ℚ_[p]))
  rw [norm_inv, he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (padicValNat_factorial_le p n)

/-- A sufficient disk, uniform over complete normed extensions of ℚ_p.
The factorial bound gives a geometric majorant with ratio less than 1/2. -/
theorem sigmaExp_radius [CompleteSpace L] (c x : L)
    (h : (p : ℝ) * ‖c * x ^ 2 / 2‖ < 1 / 2) :
    Summable (fun n : ℕ => ‖coeff n (sigmaExp c) * x ^ n‖) ∧
    ‖NormedSpace.exp (c * x ^ 2 / 2) - 1‖ < 1 := by
  let z := c * x ^ 2 / 2
  let r := (p : ℝ) * ‖z‖
  let f (n : ℕ) := (n.factorial : L)⁻¹ * z ^ n
  have hr : r < 1 / 2 := h
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := by linarith
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hb (n : ℕ) : ‖f n‖ ≤ r ^ n := by
    unfold f r
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (sigma_factorial_norm p n) (by positivity)
  have hf : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg
  constructor
  · apply Summable.even_add_odd
    · simpa only [sigmaExp_even, f, z] using hf
    · simp only [sigmaExp_odd, zero_mul, norm_zero]
      exact summable_zero
  · have ht : (∑' n, ‖f n‖) < 2 := by
      refine lt_of_le_of_lt (hf.tsum_le_tsum hb hg) ?_
      rw [tsum_geometric_of_lt_one hr0 hr1, inv_lt_iff_one_lt_mul₀ (by linarith : 0 < 1 - r)]
      linarith
    have h0 : f 0 = 1 := by simp [f]
    rw [hf.tsum_eq_zero_add, h0, norm_one] at ht
    have he : NormedSpace.exp z = ∑' n, f n := by
      rw [NormedSpace.exp_eq_tsum L]
      rfl
    change ‖NormedSpace.exp z - 1‖ < 1
    rw [he, hf.of_norm.tsum_eq_zero_add, h0, add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_tsum_le_tsum_norm
      ((summable_nat_add_iff 1).mpr hf)) (by linarith)

end Q484.Signed
