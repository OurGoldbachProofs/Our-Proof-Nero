import Mathlib

namespace Q484.Readout
open Filter

theorem letterRadius (b m₀ r₃ n : ℕ) {B₃ T₃ M₁ : ℝ}
    (hB : 1 ≤ B₃) (hT : 1 ≤ T₃) (hM : 1 ≤ M₁)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᶠ j in atTop,
      let W := R j ^ (b*r₃+1)
      let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
      let eta := (R j ^ b)⁻¹
      0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ r ≤ 1 / (2 * M₁ * W ^ m₀) ∧
      r < eta / T₃ ∧ max 2 (B₃ * ((8 * eta)^r₃)⁻¹) * 2 ^ n ≤ W := by
  filter_upwards [hR.eventually (eventually_ge_atTop 1),
    hR.eventually (eventually_ge_atTop (2*M₁)),
    hR.eventually (eventually_gt_atTop T₃),
    hR.eventually (eventually_ge_atTop (max 2 B₃ * 2 ^ n))]
    with j hj hm ht hw
  have hpos : 0 < R j := zero_lt_one.trans_le hj
  have hmp := zero_lt_one.trans_le hM
  have htp := zero_lt_one.trans_le hT
  have hbp := zero_lt_one.trans_le hB
  dsimp only
  refine ⟨by positivity, by exact (div_le_self (by norm_num) (one_le_pow₀ hj)), one_le_pow₀ hj, ?_, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    rw [← pow_mul, mul_comm (2 * M₁), Nat.add_assoc ((b*r₃+1)*m₀) b 2, pow_add (R j) ((b*r₃+1)*m₀) (b+2)]
    exact mul_le_mul_of_nonneg_left
      (hm.trans (show R j ≤ R j ^ (b+2) by simpa only [pow_one] using pow_le_pow_right₀ hj (show 1 ≤ b+2 by omega))) (by positivity)
  · rw [show (R j ^ b)⁻¹ / T₃ = 1 / (R j ^ b * T₃) by field_simp]
    apply one_div_lt_one_div_of_lt (by positivity)
    calc
      _ < R j ^ b * R j := mul_lt_mul_of_pos_left ht (by positivity)
      _ = R j ^ (b+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hj (by omega)
  · have hpow : ((8 * (R j ^ b)⁻¹)^r₃)⁻¹ ≤ R j ^ (b*r₃) := by
      rw [← inv_pow, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_inv_rev, inv_inv]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hm' : max 2 (B₃ * ((8 * (R j ^ b)⁻¹)^r₃)⁻¹) ≤
        max 2 B₃ * R j ^ (b*r₃) := by
      apply max_le
      · exact (le_max_left _ _).trans (le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ hj))
      · exact mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℝ) ≤ 2 ^ n)).trans
    rw [pow_succ (R j) (b*r₃), mul_comm (max 2 B₃), mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)

end Q484.Readout

