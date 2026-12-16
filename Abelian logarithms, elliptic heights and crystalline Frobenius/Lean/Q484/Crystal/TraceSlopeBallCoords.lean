import Mathlib

namespace Q484.Crystal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem trace_slope_ball_norm (a b x y : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : y^2 = x^3 + a*x + b) (hx : 1 < ‖x‖) : ‖y‖^2 = ‖x‖^3 := by
  have he : ‖a*x + b‖ ≤ ‖x‖ := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ?_ (hb.trans hx.le)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  have hd : ‖a*x + b‖ < ‖x^3‖ := by
    rw [norm_pow]
    apply he.trans_lt
    simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1 < (3 : ℕ) by decide)
  rw [← norm_pow, h, add_assoc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne',
    max_eq_left hd.le, norm_pow]

theorem trace_slope_ball_coords (a b x y : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : y^2 = x^3 + a*x + b) (hx : 1 < ‖x‖) :
    y ≠ 0 ∧ 0 < ‖x/y‖ ∧ ‖x/y‖ < 1 ∧ ‖x‖ * ‖x/y‖^2 = 1 ∧
      ‖1/y‖ = ‖x/y‖^3 ∧ 1/y = (x/y)^3 + a*(x/y)*(1/y)^2 + b*(1/y)^3 := by
  have he := trace_slope_ball_norm a b x y ha hb h hx
  have hxy : ‖x‖ < ‖y‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg y)
    rw [he]
    exact pow_lt_pow_right₀ hx (by decide)
  have px := zero_lt_one.trans hx
  have py := px.trans hxy
  have hy := norm_pos_iff.mp py
  refine ⟨hy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div]
    exact div_pos px py
  · rw [norm_div]
    exact (div_lt_one py).mpr hxy
  · rw [norm_div,div_pow,he,← mul_div_assoc]
    exact (div_eq_one_iff_eq (pow_ne_zero 3 px.ne')).mpr (by ring)
  · rw [norm_div,norm_one,norm_div,div_pow,← he]
    exact (div_eq_div_iff py.ne' (pow_ne_zero 3 py.ne')).mpr (by ring)
  · field_simp
    linear_combination h

end Q484.Crystal
