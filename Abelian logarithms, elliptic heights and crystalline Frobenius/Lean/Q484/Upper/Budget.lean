import Q484.Scales.Limits

namespace Q484.Upper
open Filter Q484.Scales Q484.Main

/-- Fixed losses, the lattice basis cost and any fixed power of the
auxiliary scale fit simultaneously in any positive part of log D. -/
theorem rank_log_budget {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ r in atTop, C * (1 + (count b r (j r) : ℝ) +
      Real.log (Real.log (stageSize d (level b d r) (j r) : ℝ)) ^ 2) <
      ε * Real.log (degree b r (j r) : ℝ) := by
  have he : 0 < ε / (4 * C) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (degree_top_stages hb hj).eventually (eventually_ge_atTop 2),
    (scale_limits hb hj).1.def he, (scale_limits hb hj).2.2.2.def he]
    with r hr hd hs ht
  have ht1 : (1 : ℝ) ≤ count b r (j r) := by
    exact_mod_cast (show 1 ≤ count b r (j r) from one_le_pow₀ hr)
  have hl : 0 < Real.log (degree b r (j r) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < degree b r (j r) from hd)
  simp only [Real.norm_eq_abs, abs_of_pos hl] at hs ht
  rw [abs_of_nonneg (sq_nonneg (Real.log (Real.log
    (stageSize d (level b d r) (j r) : ℝ))))] at hs
  rw [abs_of_nonneg (show (0 : ℝ) ≤ count b r (j r) by linarith)] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * C)] at hs ht
  linarith only [hs, ht, mul_le_mul_of_nonneg_left ht1 hC.le, mul_pos hε hl]

theorem rank_exp_budget {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ r in atTop, Real.exp (C * (1 + (count b r (j r) : ℝ) +
      Real.log (Real.log (stageSize d (level b d r) (j r) : ℝ)) ^ 2)) <
      (degree b r (j r) : ℝ) ^ ε := by
  filter_upwards [rank_log_budget hb hj hC hε,
    (degree_top_stages hb hj).eventually (eventually_ge_atTop 1)] with r h hd
  have hp : (0 : ℝ) < degree b r (j r) := by
    exact_mod_cast (show 0 < degree b r (j r) from hd)
  rw [Real.rpow_def_of_pos hp, mul_comm _ ε]
  exact Real.exp_lt_exp.mpr h

/-- With eta = 1/2, the lattice and auxiliary losses leave a strict
margin even at the maximal tensor dimension. -/
theorem window_rank_budget {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ r in atTop, ∀ x loss : ℝ, x ≤ 1 / 50 →
      loss ≤ Real.exp (C * (1 + (count b r (j r) : ℝ) +
        Real.log (Real.log (stageSize d (level b d r) (j r) : ℝ)) ^ 2)) →
      ((window b r (j r) : ℝ) ^ count b r (j r)) ^ ((1 : ℝ) / 2 + x) * loss <
        (window b r (j r) : ℝ) ^ count b r (j r) := by
  filter_upwards [rank_exp_budget hb hj hC (by norm_num : (0 : ℝ) < 12 / 25),
    (degree_top_stages hb hj).eventually (eventually_ge_atTop 1)] with r h hd
  intro x loss hx hl
  have hD : (1 : ℝ) ≤ degree b r (j r) := by exact_mod_cast hd
  have hp : (0 : ℝ) < degree b r (j r) := by linarith
  rw [← Nat.cast_pow]
  change (degree b r (j r) : ℝ) ^ ((1 : ℝ) / 2 + x) * loss <
    (degree b r (j r) : ℝ)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (hl.trans_lt h)
    (Real.rpow_pos_of_pos hp _)) ?_
  rw [← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le hD
    (show (1 : ℝ) / 2 + x + 12 / 25 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

end Q484.Upper
