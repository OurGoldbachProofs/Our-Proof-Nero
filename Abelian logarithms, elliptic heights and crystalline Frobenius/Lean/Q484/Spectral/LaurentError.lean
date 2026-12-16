import Q484.Spectral.Dyadic

namespace Q484.Spectral

/-- Lines 4796–4803. A discarded exponent is at most -m-1. -/
theorem dyadicTrunc_error (s : Finset ℤ) (c : ℤ → ℤ) (m : ℕ) :
    |(∑ i ∈ s, (c i : ℝ) * (2 : ℝ) ^ i) - dyadicTrunc s c m| ≤
      (∑ i ∈ s, |(c i : ℝ)|) / 2 ^ (m + 1) := by
  unfold dyadicTrunc
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  split_ifs with h
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i), div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← zpow_natCast (2 : ℝ) (m + 1), ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- The squared Frobenius error, with a separate Laurent support for each entry. -/
theorem dyadicTrunc_frobenius_sq {ι : Type*} (entries : Finset ι)
    (s : ι → Finset ℤ) (c : ι → ℤ → ℤ) (m : ℕ) :
    (∑ j ∈ entries, ((∑ i ∈ s j, (c j i : ℝ) * (2 : ℝ) ^ i) -
      dyadicTrunc (s j) (c j) m) ^ 2) ≤
    (∑ j ∈ entries, (∑ i ∈ s j, |(c j i : ℝ)|) ^ 2) / (2 ^ (m + 1)) ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← div_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (dyadicTrunc_error (s j) (c j) m) 2

end Q484.Spectral
