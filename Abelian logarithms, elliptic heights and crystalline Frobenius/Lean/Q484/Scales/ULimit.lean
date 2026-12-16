import Q484.Scales.PaperDefs

namespace Q484.Scales

open Filter Asymptotics

private theorem u_input_top : Tendsto X atTop atTop := by
  have h : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [tendsto_atTop.1 h (a * Real.log 2)] with m hm
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hm

theorem U_top {k : ℕ} (hk : 0 < k) : Tendsto (auxU k) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [tendsto_atTop.1 u_input_top 1,
    tendsto_atTop.1 u_input_top (n : ℝ)] with m hm hn
  have hp : X m ≤ X m ^ (10 * k) := by
    simpa using pow_le_pow_right₀ hm (show 1 ≤ 10 * k by omega)
  exact Nat.cast_le.mp (hn.trans (hp.trans (Nat.le_ceil _)))

theorem U_pos (k : ℕ) : ∀ᶠ m : ℕ in atTop, 0 < auxU k m := by
  filter_upwards [tendsto_atTop.1 u_input_top 1] with m hm
  have h : (1 : ℝ) ≤ (auxU k m : ℝ) :=
    (one_le_pow₀ hm (n := 10 * k)).trans (Nat.le_ceil _)
  exact_mod_cast (show (0 : ℝ) < (auxU k m : ℝ) from zero_lt_one.trans_le h)

theorem U_log (k : ℕ) :
    (fun m => Real.log (auxU k m : ℝ)) =o[atTop] (fun m => Real.log (smoothR m)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun m => Real.log (X m)) atTop atTop :=
    Real.tendsto_log_atTop.comp u_input_top
  filter_upwards [tendsto_atTop.1 u_input_top 2,
    tendsto_atTop.1 ht ((((10 * k : ℕ) : ℝ) + 1) * Real.log 2 / ε),
    U_pos k] with m hm he hu
  have hx : 1 ≤ X m := by linarith
  have hxp : 0 < X m := by linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hm
  have hp : 1 ≤ X m ^ (10 * k) := one_le_pow₀ hx
  have hc : (auxU k m : ℝ) ≤ 2 * X m ^ (10 * k) := by
    unfold auxU
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)
  have hu' : (1 : ℝ) ≤ (auxU k m : ℝ) := by exact_mod_cast (show 1 ≤ auxU k m from hu)
  have hr : Real.log (smoothR m) = (Real.log (X m)) ^ 2 / Real.log 2 := by
    unfold smoothR
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.logb]
    field_simp
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu'), Real.norm_eq_abs, hr,
    abs_of_nonneg (by positivity)]
  refine (Real.log_le_log (zero_lt_one.trans_le hu') hc).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  calc
    _ ≤ (((10 * k : ℕ) : ℝ) + 1) * Real.log (X m) := by linarith
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ h2]
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he) (h2.le.trans hl)
      nlinarith only [h]

end Q484.Scales
