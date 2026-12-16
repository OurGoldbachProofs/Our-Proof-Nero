import Mathlib

namespace Q484.Signed

variable {K : Type*} [NormedField K] {a : ℕ → K} {C B : ℝ} {x : K}

theorem sigma_absolute (hB : 0 ≤ B) (ha : ∀ n, ‖a n‖ ≤ C * B ^ n)
    (hx : ‖x‖ * B < 1) : Summable (fun n => ‖a n * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg x) hB) hx).mul_left C)
  intro n
  rw [norm_mul, norm_pow, mul_comm ‖x‖ B, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

variable [CompleteSpace K]

theorem sigma_hasSum (hB : 0 ≤ B) (ha : ∀ n, ‖a n‖ ≤ C * B ^ n)
    (hx : ‖x‖ * B < 1) :
    HasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n) :=
  (sigma_absolute hB ha hx).of_norm.hasSum

/-- A uniform radius for the linear term to dominate its tail.
The geometric majorant works even for archimedean norms. -/
theorem sigma_linear_radius (hB : 0 < B) (hC : 0 < C)
    (ha : ∀ n, ‖a n‖ ≤ C * B ^ n) (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : K, x ≠ 0 → ‖x‖ < r →
      ‖x‖ * B < 1 ∧ ∀ S : K, HasSum (fun n => a n * x ^ n) S →
        ‖S - a 1 * x‖ < ‖a 1 * x‖ := by
  have h1 := norm_pos_iff.mpr ha1
  refine ⟨min ((1/2) / B) (‖a 1‖ / (2 * C * B ^ 2)), by positivity, ?_⟩
  intro z hz hr
  obtain ⟨hu, hv⟩ := lt_min_iff.mp hr
  have hq := (lt_div_iff₀ hB).mp hu
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 2 * C * B ^ 2)).mp hv
  refine ⟨by linarith, ?_⟩
  intro S hS
  have hs := hS.summable.sum_add_tsum_nat_add 2
  rw [hS.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [ha0, zero_mul, zero_add, pow_one] at hs
  rw [← hs, add_sub_cancel_left, norm_mul]
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (C * B ^ 2 * ‖z‖ ^ 2)
  have hbound (n : ℕ) : ‖a (n + 2) * z ^ (n + 2)‖ ≤
      C * B ^ 2 * ‖z‖ ^ 2 * ((1:ℝ)/2) ^ n := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ C * B ^ (n + 2) * ‖z‖ ^ (n + 2) :=
        mul_le_mul_of_nonneg_right (ha _) (by positivity)
      _ = C * B ^ 2 * ‖z‖ ^ 2 * (‖z‖ * B) ^ n := by
        rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hq.le n) (by positivity)
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hg
  refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm ht).trans
    (ht.tsum_le_tsum hbound hg)) ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)]
  convert mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hz) using 1
  ring

end Q484.Signed
