import Q484.Mixed.ExpRadius

namespace Q484.Mixed

open NormedSpace Filter
open scoped NNReal ENNReal

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
  {p : ℕ} {r : ℝ}

theorem exp_term_half (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : F)‖)
    {x : F} (hx : ‖x‖ ≤ r / 2) (i : ℕ) :
    ‖x ^ i / (i.factorial : F)‖ ≤ (1 / 2 : ℝ) ^ i := by
  have hf := factorial_norm_ge_pow hp hsmall hr.le hr1 hrp i
  rw [norm_div, norm_pow, div_le_iff₀ ((pow_pos hr i).trans_le hf)]
  calc
    ‖x‖ ^ i ≤ (1 / 2 * r) ^ i :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem exp_hasSum_half [CompleteSpace F] (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : F)‖)
    {x : F} (hx : ‖x‖ ≤ r / 2) :
    HasSum (fun i : ℕ => x ^ i / (i.factorial : F)) (exp x) ∧
      ∀ i : ℕ, ‖x ^ i / (i.factorial : F)‖ ≤ (1 / 2 : ℝ) ^ i := by
  have hball : x ∈ Metric.eball (0 : F) (expSeries F F).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ (expSeries_radius_ge_of_pow hp hsmall
      (r := ⟨r, hr.le⟩) hr1 hrp)
    apply ENNReal.coe_lt_coe.mpr
    change ‖x‖ < r
    exact hx.trans_lt (half_lt_self hr)
  exact ⟨expSeries_div_hasSum_exp_of_mem_ball F x hball,
    exp_term_half hp hsmall hr hr1 hrp hx⟩

/-- For ultrametric sums a uniform bound on the tail terms also bounds
the error of truncation, with no geometric-series factor. -/
theorem exp_tail_half [CompleteSpace F] (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : F)‖)
    {x : F} (hx : ‖x‖ ≤ r / 2) (n : ℕ) :
    ‖exp x - ∑ i ∈ Finset.range n, x ^ i / (i.factorial : F)‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hs := (hasSum_nat_add_iff' n).mpr (exp_hasSum_half hp hsmall hr hr1 hrp hx).1
  apply le_of_tendsto hs.tendsto_sum_nat.norm
  refine Eventually.of_forall fun m => ?_
  induction m with
  | zero => rw [Finset.sum_range_zero, norm_zero]; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    refine (exp_term_half hp hsmall hr hr1 hrp hx _).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end Q484.Mixed
