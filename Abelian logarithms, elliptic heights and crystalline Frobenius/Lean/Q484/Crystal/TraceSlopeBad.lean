import Mathlib

namespace Q484.Crystal
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem trace_slope_bad (N : ℕ) (b : K) (s X Y Z : ℕ → K) (C : ℝ) (hC : 0 ≤ C)
    (hsum : (N : K) * b = ∑ i ∈ Finset.range N, s i)
    (heq : ∀ i < N, s i ^ 2 = X i + Y i + Z i)
    (hx : ∀ i < N, ‖X i‖ ≤ C^2) (hy : ∀ i < N, ‖Y i‖ ≤ C^2)
    (hz : ∀ i < N, ‖Z i‖ ≤ C^2) :
    ‖(N : K)‖ * ‖b‖ ≤ C := by
  rw [← norm_mul,hsum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
  intro i hi
  have lt := Finset.mem_range.mp hi
  apply le_of_sq_le_sq _ hC
  rw [← norm_pow,heq i lt]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hx i lt) (hy i lt))) (hz i lt))

theorem trace_slope_bad_sqrt (N : ℕ) (b : K) (s X Y Z : ℕ → K) (Cw : ℝ)
    (hN : (N : K) ≠ 0) (hsum : (N : K) * b = ∑ i ∈ Finset.range N, s i)
    (heq : ∀ i < N, s i ^ 2 = X i + Y i + Z i)
    (hx : ∀ i < N, ‖X i‖ ≤ (Real.sqrt Cw / ‖(N : K)‖)^2)
    (hy : ∀ i < N, ‖Y i‖ ≤ (Real.sqrt Cw / ‖(N : K)‖)^2)
    (hz : ∀ i < N, ‖Z i‖ ≤ (Real.sqrt Cw / ‖(N : K)‖)^2) :
    ‖b‖ ≤ Real.sqrt Cw / ‖(N : K)‖^2 := by
  rw [pow_two,← div_div,le_div_iff₀ (norm_pos_iff.mpr hN),mul_comm]
  exact trace_slope_bad N b s X Y Z _ (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hsum heq hx hy hz

theorem trace_slope_bad_weight (N : ℕ) (b : K) (s X Y Z : ℕ → K) (Cw : ℝ)
    (hCw : 0 ≤ Cw) (hN : (N : K) ≠ 0)
    (hsum : (N : K) * b = ∑ i ∈ Finset.range N, s i)
    (heq : ∀ i < N, s i ^ 2 = X i + Y i + Z i)
    (hx : ∀ i < N, ‖X i‖ ≤ Cw / ‖(N : K)‖^2)
    (hy : ∀ i < N, ‖Y i‖ ≤ Cw / ‖(N : K)‖^2)
    (hz : ∀ i < N, ‖Z i‖ ≤ Cw / ‖(N : K)‖^2) :
    ‖b‖ ≤ Real.sqrt Cw / ‖(N : K)‖^2 := by
  apply trace_slope_bad_sqrt N b s X Y Z Cw hN hsum heq
  · simpa only [div_pow,Real.sq_sqrt hCw] using hx
  · simpa only [div_pow,Real.sq_sqrt hCw] using hy
  · simpa only [div_pow,Real.sq_sqrt hCw] using hz

end Q484.Crystal
