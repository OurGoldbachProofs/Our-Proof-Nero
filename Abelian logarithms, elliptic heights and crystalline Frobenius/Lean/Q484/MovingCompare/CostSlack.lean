import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget

namespace Q484.MovingCompare
open Filter Q484.Scales

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem cost_slack {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {C : ℝ} (hC : 0 < C) (a : ℝ) :
    ∀ᶠ n in atTop,
      let u := (auxU k (m n) : ℝ)
      let W := (m n : ℝ) * smoothR (m n)^C
      u^400 ≤ W ∧ u^400 * (W + precision a (m n) (D n) + 1) ≤ (2 : ℝ)^u := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 3),
    h.m_top.eventually (Q484.Scales.grid_size hk 5),
    (h.U_R k (↑(400 : ℕ)) hC).bound zero_lt_one,
    h.precision_square 0 C, h.precision_square a 0] with n hm hg hu hw hp
  intro u W
  have hm3 : (3 : ℝ) ≤ m n := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m n := by linarith only [hm3]
  have hr := Real.rpow_pos_of_pos (smoothR_pos (m n)) C
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos hr, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (auxU k (m n) : ℝ)^400)] at hu
  have hw' : W ≤ (m n : ℝ)^2 := by
    simpa only [W, precision, mul_zero, Real.rpow_zero, mul_one] using hw
  simp only [Real.rpow_zero, mul_one] at hp
  have hus : u^400 ≤ W := hu.trans (le_mul_of_one_le_left hr.le hm1)
  refine ⟨hus, ?_⟩
  have ht : W + precision a (m n) (D n) + 1 ≤ (m n : ℝ)^3 := by
    linarith only [hw',hp,one_le_pow₀ hm1 (n := 2),
      mul_le_mul_of_nonneg_left hm3 (sq_nonneg (m n : ℝ))]
  have hpos : 0 ≤ W + precision a (m n) (D n) + 1 := by
    unfold W precision
    positivity
  refine (mul_le_mul (hus.trans hw') ht hpos (sq_nonneg _)).trans ?_
  rw [← pow_add, show (2+3 : ℕ) = 5 by decide]
  unfold u
  rw [Real.rpow_natCast]
  exact_mod_cast hg

end Q484.MovingCompare
