import Q484.Mixed.Places

namespace Q484.Mixed

variable {K T : Type*} [Field K] [Fintype T]

theorem laurent_log_bound (w : AbsoluteValue K ℝ)
    (y a : T → Kˣ) (r : T → ℤ) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (he : ∀ i, (y i) ^ N = (a i) ^ j) :
    |Real.log (w (∏ i, (y i : K) ^ (r i)))| ≤
      ∑ i, |(r i : ℝ)| * |Real.log (w (a i : K))| := by
  have hn : ∀ i ∈ (Finset.univ : Finset T), w ((y i : K) ^ (r i)) ≠ 0 := by
    intro i _
    exact (w.pos (zpow_ne_zero _ (y i).ne_zero)).ne'
  rw [map_prod, Real.log_prod hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hpow : (y i : K) ^ N = (a i : K) ^ j := by
    simpa using congrArg (fun u : Kˣ => (u : K)) (he i)
  have hb := toricCost_root_le w hN hj (a i).ne_zero hpow
  rw [toricCost_eq w _ (y i).ne_zero] at hb
  rw [map_zpow₀, Real.log_zpow, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem laurent_log_linear_bound (w : AbsoluteValue K ℝ)
    (y a : T → Kˣ) (r : T → ℤ) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (he : ∀ i, (y i) ^ N = (a i) ^ j) {m : ℝ} (hr : ∀ i, |(r i : ℝ)| ≤ m) :
    |Real.log (w (∏ i, (y i : K) ^ (r i)))| ≤
      m * ∑ i, |Real.log (w (a i : K))| := by
  refine (laurent_log_bound w y a r hN hj he).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)

end Q484.Mixed
