import Q484.Quant.StageHeight

open Filter Topology Asymptotics

namespace Q484.Quant

theorem minor_power_limit {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    {a : ℝ} (ha : 1 < a) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n => (⌈C * (1 + v n)⌉₊ : ℝ) * Real.log (v n ^ a) / (v n ^ a))
      atTop (𝓝 0) := by
  have hu := ((isLittleO_log_rpow_atTop (sub_pos.mpr ha)).tendsto_div_nhds_zero.comp hv
    ).const_mul ((2 * C + 1) * a)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hv.eventually (eventually_gt_atTop 1)] with n hn
    have hp := zero_lt_one.trans hn
    have hl := Real.log_pos hn
    have ha' := zero_lt_one.trans ha
    rw [Real.log_rpow hp]
    positivity
  · filter_upwards [hv.eventually (eventually_gt_atTop 1)] with n hn
    have hp := zero_lt_one.trans hn
    have hl := Real.log_pos hn
    have ha' := zero_lt_one.trans ha
    have hb : (⌈C * (1 + v n)⌉₊ : ℝ) ≤ (2 * C + 1) * v n := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (1 + v n))).le.trans ?_
      nlinarith
    change _ ≤ (2 * C + 1) * a * (Real.log (v n) / (v n ^ (a - 1)))
    rw [Real.log_rpow hp, Real.rpow_sub hp, Real.rpow_one, div_div_eq_mul_div]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (mul_nonneg ha'.le hl.le))
      (Real.rpow_nonneg hp.le a)).trans ?_
    exact le_of_eq (by ring)

namespace QuantitativeInput

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

theorem minor_limit (x : QuantitativeInput r u E z)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ)) {A : ℝ} (hA : 1 ≤ A)
    (y : ℕ → ℕ → ℝ) (h0 : ∀ n, y n 0 = A * Real.log (coeffHeight (x.f n)))
    (step : ∀ n j, 1 ≤ j → j < u → y n j = (y n (j - 1)) ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ)))
    (j : ℕ) (hj0 : 1 ≤ j) (hj : j < u) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n => (⌈C * (1 + y n (j-1))⌉₊ : ℝ) * Real.log (y n j) / y n j)
      atTop (𝓝 0) := by
  have hp := (x.stage_height hk hA y h0 step (j-1) (by omega)).1
  have hj' : (1 : ℝ) ≤ ((u - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u-j by omega)
  have ha := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk
  have hb := ha.trans_lt (lt_add_of_pos_right _ x.he)
  have hc := hb.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hb).le hj')
  refine (minor_power_limit hp hc C hC).congr' ?_
  filter_upwards with n
  rw [step n j hj0 hj]

end QuantitativeInput
end Q484.Quant
