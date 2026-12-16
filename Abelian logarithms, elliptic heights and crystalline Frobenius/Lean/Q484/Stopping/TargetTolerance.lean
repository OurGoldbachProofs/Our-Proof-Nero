import Q484.Scales.Absorption

namespace Q484.Stopping
open Q484.Scales Filter

theorem target_tolerance {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ}
    (ha : 0 < a) (z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let p := precision a (m i) (D i)
      let δ := (2:ℝ)^(-4*p)
      let tol := (2:ℝ)^(-3*p)
      (2:ℝ)^((m i:ℝ)*R^(2*z+2)) * δ ≤ tol ∧
      tol + tol ≤ (2:ℝ)^(-2*p) ∧
      (2:ℝ)^((m i:ℝ)*R^(2*(z+1)+1)) + (tol+tol) ≤
        (2:ℝ)^((m i:ℝ)*R^(2*z+4)) ∧ (2:ℝ)^(-(m i:ℝ)^4/2) ≤ δ := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (h.R_D (2*z+2) (show 0 < 2*a by positivity)).def zero_lt_one, h.precision_square a 0, h.m_top.eventually (eventually_ge_atTop 4)] with i hm hd hr hs hp2 hm4
  intro R p δ tol
  have hm' : 1 ≤ (m i:ℝ) := by exact_mod_cast hm
  have hd' : 1 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hr' : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hp : 1 ≤ p := one_le_mul_of_one_le_of_one_le hm'
    (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))
  have hrd : R^(2*z+2) ≤ (D i:ℝ)^(2*a) := by
    change ‖R^(2*z+2)‖ ≤ 1 * ‖(D i:ℝ)^(2*a)‖ at hs
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _),
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (D i:ℝ)) _), one_mul] at hs
  have ht : tol + tol ≤ (2:ℝ)^(-2*p) := by
    change (2:ℝ)^(-3*p) + 2^(-3*p) ≤ _
    rw [← two_mul]

    calc
      _ = (2:ℝ)^((1:ℝ)+(-3*p)) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨?_,ht,?_,?_⟩
  · change (2:ℝ)^((m i:ℝ)*R^(2*z+2)) * 2^(-4*p) ≤ 2^(-3*p)
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    have hmp : (m i:ℝ)*R^(2*z+2) ≤ p := mul_le_mul_of_nonneg_left hrd (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · let x := (m i:ℝ)*R^(2*(z+1)+1)
    have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hm'
      (Real.one_le_rpow hr1 (by positivity : 0 ≤ 2*(z+1)+1))
    have htx : tol+tol ≤ (2:ℝ)^x := ht.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hxx : x+1 ≤ (m i:ℝ)*R^(2*z+4) := by
      rw [show 2*z+4 = (2*(z+1)+1)+1 by ring,
        Real.rpow_add (by linarith : 0 < R), Real.rpow_one, ← mul_assoc]
      change x+1 ≤ x*R
      nlinarith
    calc
      _ ≤ (2:ℝ)^x + 2^x := add_le_add le_rfl htx
      _ = (2:ℝ)^(x+1) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxx

  · have hm4' : 4 ≤ (m i:ℝ) := by exact_mod_cast hm4
    have hp' : p ≤ (m i:ℝ)^2 := by simpa using hp2
    have hm8 : 8 ≤ (m i:ℝ)^2 := by nlinarith
    change (2:ℝ)^(-(m i:ℝ)^4/2) ≤ 2^(-4*p)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h8 : 8*p ≤ (m i:ℝ)^4 := calc
      8*p ≤ 8*(m i:ℝ)^2 := mul_le_mul_of_nonneg_left hp' (by norm_num)
      _ ≤ (m i:ℝ)^2 * (m i:ℝ)^2 := mul_le_mul_of_nonneg_right hm8 (sq_nonneg _)
      _ = _ := by ring
    linarith only [h8]

end Q484.Stopping


