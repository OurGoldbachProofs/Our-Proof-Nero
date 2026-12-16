import Mathlib

namespace Q484.Local

/-- L980–996. Evaluate one multivariate monomial on the closed polydisc.
Use the support sum for the degree in corrected_jet_error. -/
theorem taylorMonomialBound {σ K : Type*} [NormedField K]
    (z : σ → K) {r : ℝ} (hz : ∀ i, ‖z i‖ ≤ r) (a : σ →₀ ℕ) :
    ‖∏ i ∈ a.support, z i ^ a i‖ ≤ r ^ (∑ i ∈ a.support, a i) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · exact fun i _ => norm_nonneg _
  · intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

/-- L992–996. A fixed loss of c bits per Taylor degree suffices once
the truncation order covers the chart and jet cost H plus 40P bits. -/
theorem taylorPrecision {M r δ H c P : ℝ} {A : ℕ}
    (hr : 0 ≤ r) (hd : 0 < δ)
    (chart : M ≤ (2 : ℝ) ^ H) (ratio : r / δ ≤ (2 : ℝ) ^ (-c))
    (budget : H + 40 * P ≤ c * ((A : ℝ) + 1)) :
    M * (r / δ) ^ (A + 1) ≤ (2 : ℝ) ^ (-40 * P) := by
  calc
    _ ≤ (2 : ℝ) ^ H * ((2 : ℝ) ^ (-c)) ^ (A + 1) :=
      mul_le_mul chart (pow_le_pow_left₀ (div_nonneg hr hd.le) ratio _)
        (pow_nonneg (div_nonneg hr hd.le) _) (by positivity)
    _ = (2 : ℝ) ^ (H + (-c) * ((A + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      push_cast
      linarith

/-- Once H is at most P, the same choice of C works for all rows. -/
theorem taylorOrderBudget {H P c C : ℝ} (hp : 0 ≤ P) (hc : 0 < c)
    (small : H ≤ P) (scale : 41 ≤ c * C) :
    H + 40 * P ≤ c * ((⌈C * P⌉₊ : ℝ) + 1) := by
  calc
    _ ≤ 41 * P := by linarith
    _ ≤ c * C * P := mul_le_mul_of_nonneg_right scale hp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((Nat.le_ceil (C * P)).trans (le_add_of_nonneg_right zero_le_one)) hc.le

end Q484.Local
