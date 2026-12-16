import Q484.Scales.Absorption

namespace Q484.Upper
open Q484.Scales Filter

theorem phasePerturbScale {m D : ℕ → ℕ} (h : PaperScale m D) (a z : ℝ) :
    ∀ᶠ i in atTop, (2:ℝ)^((m i:ℝ)*smoothR (m i)^(2*z+2)) *
      (2:ℝ)^(-((m i:ℝ)^3)) ≤ (2:ℝ)^(-2*precision a (m i) (D i)) := by
  filter_upwards [h.precision_square 0 (2*z+2), h.precision_square a 0,
    h.m_top.eventually (eventually_ge_atTop 4)] with i hr hp hm
  simp only [precision, mul_zero, Real.rpow_zero, mul_one] at hr
  rw [Real.rpow_zero, mul_one] at hp
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hm' : (4:ℝ) ≤ m i := by exact_mod_cast hm
  have hsq : 3 ≤ (m i:ℝ) := by linarith
  linarith only [hr, hp, mul_le_mul_of_nonneg_right hsq (sq_nonneg (m i:ℝ))]

end Q484.Upper
