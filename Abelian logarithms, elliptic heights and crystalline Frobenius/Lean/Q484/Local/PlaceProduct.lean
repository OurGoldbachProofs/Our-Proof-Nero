import Mathlib

namespace Q484.Local

open NumberField Module

/-- Convert the finiteRows reciprocal to binary logarithmic cost. -/
theorem inverse_binary_cost {x : ℝ} (hx : 0 < x) :
    x⁻¹ = (2 : ℝ) ^ (-Real.log x / Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm (Real.log 2), div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_neg, Real.exp_log hx]

theorem infinite_weight_normalized (K : Type*) [Field K] [NumberField K] :
    ∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K = 1 := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ K from Module.finrank_pos).ne'
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hd]

/-- Mathlib's finite absolute values include local degree. The only
remaining weight on the finite side is the reciprocal global degree.
Apply this to n = 2^B and n = (s!)^c. -/
theorem finite_integer_binary_cost {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (hn : n ≠ 0) (s : Finset (FinitePlace K))
    (hs : ∀ v : FinitePlace K, v ∉ s → v (n : K) = 1) :
    ∑ v ∈ s, (-Real.log (v (n : K)) / Real.log 2) / finrank ℚ K =
      Real.log n / Real.log 2 := by
  classical
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ K from Module.finrank_pos).ne'
  have hv (v : FinitePlace K) (_ : v ∈ s) : v (n : K) ≠ 0 := by
    exact (map_ne_zero v).mpr hnK
  have h := NumberField.prod_abs_eq_one hnK
  have hf : (∏ᶠ v : FinitePlace K, v (n : K)) = ∏ v ∈ s, v (n : K) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv'
    exact Classical.byContradiction fun hnot => hv' (hs v hnot)
  rw [hf] at h
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq] at h
  have hl := congrArg Real.log h
  rw [Real.log_mul (pow_ne_zero _ hnR) (Finset.prod_ne_zero_iff.mpr hv),
    Real.log_pow, Real.log_prod hv, Real.log_one] at hl
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib,
    show -(∑ v ∈ s, Real.log (v (n : K))) = (finrank ℚ K : ℝ) * Real.log n by linarith]
  have htwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp

end Q484.Local

