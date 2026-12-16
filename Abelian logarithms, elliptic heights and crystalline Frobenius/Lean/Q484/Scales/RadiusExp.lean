import Q484.Scales.Pool

namespace Q484.Scales
open Q484.Main

theorem radius_exp {d n j N L : ℕ} {z : ℂ} (hz : z ≠ 0) (hN : 1 ≤ N)
    (hL : 1 ≤ L) (hu : L ≤ stageSize d n (j+1))
    (hlarge : (1+‖z‖)/‖z‖ ≤ (stageSize d n (j+1):ℝ))
    (h4 : 4 ≤ stageSize d n (j+1)) :
    Real.exp (-((stageSize d n (j+1):ℝ)^12)) ≤ ‖(N:ℂ)*z/L‖ * radius d n j z := by
  set m := stageSize d n (j+1)
  have hz' := norm_pos_iff.mpr hz
  have hm : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hexp : m + m + m^10 ≤ m^12 := by
    have h : m ≤ m^10 := Nat.le_self_pow (by decide) m
    rw [show m^12 = m^10 * m^2 by ring]
    have hsq : 3 ≤ m^2 := by nlinarith
    nlinarith
  have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbound : (L : ℝ) * ((1 + ‖z‖) / ‖z‖) * 2^(m^10) ≤
      (N : ℝ) * Real.exp ((m : ℝ)^12) := by
    have hL' : (L : ℝ) ≤ 2^m := (Nat.cast_le.mpr hu).trans hm
    calc
      _ ≤ (2 : ℝ)^m * 2^m * 2^(m^10) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hL' (hlarge.trans hm) (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ)^(m+m+m^10) := by rw [pow_add, pow_add]
      _ ≤ (2 : ℝ)^(m^12) := pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (Real.exp 1)^(m^12) := pow_le_pow_left₀ (by norm_num) hbase _
      _ = Real.exp ((m : ℝ)^12) := by rw [← Real.exp_nat_mul, mul_one, Nat.cast_pow]
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hN)
  rw [Real.exp_neg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    radius, stageError]
  change (Real.exp ((m : ℝ)^12))⁻¹ ≤
    (N : ℝ) * ‖z‖ / L * (((2 : ℝ)^(m^10))⁻¹ / (1 + ‖z‖))
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  field_simp at hbound ⊢
  nlinarith only [hbound]

end Q484.Scales
