import Q484.OneEquation.CutScale
namespace Q484.QuantTheta
open Filter Q484.Scales Q484.MovingCompare Q484.OneEquation

theorem distanceBoth {m D : ℕ → ℕ} (scale : PaperScale m D) (d k : ℕ)
    {θ : ℝ} (ht : θ < 1) (C t : ℝ) :
    ∀ᶠ n in atTop,
      let P := (m n:ℝ)*(D n:ℝ)^((1+θ)*exponent d k)
      C*((2:ℝ)^((m n)^4))⁻¹ ≤ (2:ℝ)^(-2*P) ∧
      C*((2:ℝ)^((m n)^4))⁻¹ ≤ (2:ℝ)^(-(P*smoothR (m n)^t)) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp scale.m_top).eventually (eventually_ge_atTop C),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    cutScale scale d k 1,cutScale scale d k t] with n hm hc hd hr h₁ h₂
  intro P
  have hdim : C ≤ (2:ℝ)^(m n) := by
    refine le_trans (show C ≤ (m n:ℝ) from hc) ?_
    exact_mod_cast (Nat.lt_two_pow_self (n:=m n)).le
  have hexp : m n + (m n)^3 ≤ (m n)^4 := by
    have hmc : m n ≤ (m n)^3 := le_self_pow₀ (by omega) (by decide)
    have h := Nat.mul_le_mul_right ((m n)^3) hm
    nlinarith
  have hε : C*((2:ℝ)^((m n)^4))⁻¹ ≤ ((2:ℝ)^((m n)^3))⁻¹ := by
    rw [mul_comm,inv_mul_eq_div,div_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hdim (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp)
  have hD : (1:ℝ) ≤ D n := by exact_mod_cast hd
  have hP : P ≤ (m n:ℝ)*(D n:ℝ)^(2*exponent d k) := by
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD
      (mul_le_mul_of_nonneg_right (by linarith only [ht]) (by unfold exponent; positivity)))
      (Nat.cast_nonneg _)
  rw [Real.rpow_one] at h₁
  constructor
  · apply (hε.trans h₁).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    rw [neg_mul, mul_comm 2 P]
    exact neg_le_neg (mul_le_mul hP hr (by norm_num) (by positivity))
  · apply (hε.trans h₂).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (smoothR_pos _).le _))

#print axioms distanceBoth
end Q484.QuantTheta
