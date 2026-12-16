import Q484.MovingCompare.CostSlack

namespace Q484.MovingCompare
open Filter Q484.Scales

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem orbit_aux_slack {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {C : ℝ} (hC : 0 < C) {a : ℝ} (_ha : 0 < a) :
    ∀ᶠ n in atTop,
      let u := (auxU k (m n) : ℝ)
      let W := (m n : ℝ) * smoothR (m n)^C
      u^400 * (W * smoothR (m n) + (precision a (m n) (D n) + 3*(m n : ℝ)^10) + 1)
        ≤ (2 : ℝ)^u := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 6),
    h.m_top.eventually (Q484.Scales.grid_size hk 13),
    cost_slack h hk (show 0 < C+1 by positivity) a,
    h.precision_square 0 (C+1), h.precision_square a 0] with n hm hg hu hw hp
  intro u W
  have hm6 : (6 : ℝ) ≤ m n := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m n := by linarith only [hm6]
  have hr := smoothR_pos (m n)
  have hw' : (m n : ℝ) * smoothR (m n)^(C+1) ≤ (m n : ℝ)^2 := by
    simpa only [precision, mul_zero, Real.rpow_zero, mul_one] using hw
  have hus : u^400 ≤ (m n : ℝ)^2 := hu.1.trans hw'
  rw [Real.rpow_add hr, Real.rpow_one, ← mul_assoc] at hw'
  change W * smoothR (m n) ≤ (m n : ℝ)^2 at hw'
  simp only [Real.rpow_zero, mul_one] at hp
  have ht : W * smoothR (m n) + (precision a (m n) (D n) + 3*(m n : ℝ)^10) + 1
      ≤ (m n : ℝ)^11 := by
    rw [show (11 : ℕ) = 10+1 by decide, pow_succ (m n : ℝ) 10]
    linarith only [hw', hp, one_le_pow₀ hm1 (n := 10),
      pow_le_pow_right₀ hm1 (show 2 ≤ 10 by decide),
      mul_le_mul_of_nonneg_left hm6 (by positivity : 0 ≤ (m n : ℝ)^10)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ u^400)).trans ?_
  refine (mul_le_mul_of_nonneg_right hus (by positivity : 0 ≤ (m n : ℝ)^11)).trans ?_
  rw [← pow_add, show (2+11 : ℕ) = 13 by decide]
  unfold u
  rw [Real.rpow_natCast]
  exact_mod_cast hg

end Q484.MovingCompare
