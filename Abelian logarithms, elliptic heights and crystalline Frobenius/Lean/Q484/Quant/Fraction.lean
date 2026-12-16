import Mathlib

namespace Q484.Quant

open Filter

/-- The complement fraction beats any fixed multiple of D^(-a),
uniformly over all admissible positive group counts. -/
theorem fraction_eventually_gt (c β lam a C : ℝ) (hc : 0 < c)
    (hlam : 0 < lam) (hgap : lam * β < a) :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℕ, 0 < t → (t : ℝ) * Real.log y ≤ y ^ β →
      C * (y ^ ((t : ℝ) / lam)) ^ (-a) <
        (c / ((t : ℝ) * Real.log y)) ^ t := by
  have hδ : 0 < a / lam - β := sub_pos.mpr
    ((lt_div_iff₀ hlam).mpr (by rwa [mul_comm]))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop ((Real.log (max C 1) - Real.log c) / (a / lam - β)))]
    with y hy hlarge
  intro t ht hb
  have hy0 : 0 < y := zero_lt_one.trans hy
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht
  have hden : 0 < (t : ℝ) * Real.log y :=
    mul_pos (zero_lt_one.trans_le ht1) (Real.log_pos hy)
  have hlog := Real.log_le_log hden hb
  rw [Real.log_rpow hy0] at hlog
  have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hbound : Real.log (max C 1) <
      Real.log c - Real.log ((t : ℝ) * Real.log y) + a / lam * Real.log y := by
    have h := (div_lt_iff₀ hδ).mp hlarge
    linarith
  have hmul := lt_of_le_of_lt
    (le_mul_of_one_le_left (Real.log_nonneg (le_max_right C 1)) ht1)
    (mul_lt_mul_of_pos_left hbound (zero_lt_one.trans_le ht1))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg (Real.rpow_nonneg hy0.le _) _)) ?_
  apply (Real.log_lt_log_iff
    (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hy0 _) _))
    (pow_pos (div_pos hc hden) t)).mp
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hy0 _) _).ne',
    Real.log_rpow (Real.rpow_pos_of_pos hy0 _), Real.log_rpow hy0,
    Real.log_pow, Real.log_div hc.ne' hden.ne']
  simp only [div_eq_mul_inv] at hmul ⊢
  linarith

end Q484.Quant
