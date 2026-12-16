import Mathlib

namespace Q484.PositiveSection

theorem exp_le_pow_half (t : ℕ) {x : ℝ} (hx : x ≤ (t : ℝ) / 2) :
    Real.exp x ≤ (2 : ℝ) ^ t := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [show (t : ℝ) / 2 = (t : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h t

theorem letterBzero_le (M g t : ℕ) (C L eta : ℝ) (c : ℕ)
    (hC : 0 < C) (_hL : 0 < L) (heta : 0 < eta)
    (hCt : C ≤ 2 ^ t) (hM : (M : ℝ) ^ g ≤ 2 ^ t)
    (hexp : C * L * (eta ^ c)⁻¹ ≤ (t : ℝ) / 2) (hi : eta⁻¹ ≤ 2 ^ t) :
    C * (M : ℝ) ^ g * Real.exp (C * L * (eta ^ c)⁻¹) * eta⁻¹ ≤
      2 ^ (4 * t) := by
  calc
    _ ≤ (2 : ℝ) ^ t * 2 ^ t * 2 ^ t * 2 ^ t := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hCt hM (by positivity) (by positivity))
        (exp_le_pow_half t hexp) (Real.exp_pos _).le (by positivity)) hi
          (by positivity) (by positivity)
    _ = _ := by rw [Nat.mul_comm 4 t, pow_mul]; ring

theorem letterScalar {R L C t : ℝ} {d : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hC : 1 ≤ C) (h : C * L * R ^ d ≤ t / 2) {x : ℝ} (hx : x ≤ C * L)
    {e : ℕ} (he : e ≤ d) : x * R ^ e ≤ t / 2 := by
  exact (mul_le_mul hx (pow_le_pow_right₀ hR he)
    (pow_nonneg (zero_le_one.trans hR) e)
    (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL))).trans h

theorem letterTwo (t : ℕ) : (t : ℝ) / 2 ≤ 2 ^ t := by
  exact le_trans (by linarith [Real.add_one_le_exp ((t : ℝ) / 2)] :
    (t : ℝ) / 2 ≤ Real.exp ((t : ℝ) / 2)) (exp_le_pow_half t le_rfl)

end Q484.PositiveSection
