import Q484.ChartFull.Round

namespace Q484.ChartFull

/-- The logarithmic cost of the actual envelope in scaledLetterBound. -/
theorem scaledMassLog (n M bits : ℕ) {P B Q η t r : ℝ}
    (hP : 1 ≤ P) (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hη : 0 < η)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Real.log (1 + ((P * (B * (1 + η⁻¹) * Q^M))^(n+1) * Real.exp t *
      Real.exp r + 2 / (2 : ℝ)^bits)) ≤
      2 + (((n+1 : ℕ) : ℝ) * (Real.log P +
        (Real.log B + η⁻¹ + M * Real.log Q)) + t + r) := by
  have hp := zero_lt_one.trans_le hP
  have hb := zero_lt_one.trans_le hB
  have hq := zero_lt_one.trans_le hQ
  have he : 1 ≤ 1 + η⁻¹ := le_add_of_nonneg_right (by positivity)
  have hu : 1 ≤ (P * (B * (1 + η⁻¹) * Q^M))^(n+1) * Real.exp t * Real.exp r :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hP
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB he)
            (one_le_pow₀ hQ)))) (Real.one_le_exp ht)) (Real.one_le_exp hr)
  have hround : 2 / (2 : ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hl : Real.log (1 + η⁻¹) ≤ η⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le he)]
  have hf : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine (Real.log_le_log (by positivity)
    (show 1 + ((P * (B * (1 + η⁻¹) * Q^M))^(n+1) * Real.exp t *
      Real.exp r + 2 / (2 : ℝ)^bits) ≤
      4 * ((P * (B * (1 + η⁻¹) * Q^M))^(n+1) * Real.exp t * Real.exp r) by
        linarith only [hu, hround])).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hb.ne' (by positivity), Real.log_pow]
  exact add_le_add hf (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl hl) le_rfl))
    (Nat.cast_nonneg _)) le_rfl) le_rfl)

theorem scaledMassLogNonneg (n M bits : ℕ) {P B Q η t r : ℝ}
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hQ : 1 ≤ Q) (hη : 0 < η)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Real.log (1 + ((P * (B * (1 + η⁻¹) * Q^M))^(n+1) * Real.exp t *
      Real.exp r + 2 / (2 : ℝ)^bits)) ≤
      2 + (((n+1 : ℕ) : ℝ) * (Real.log (1 + P) +
        (Real.log (1 + B) + η⁻¹ + M * Real.log Q)) + t + r) := by
  have hq := zero_lt_one.trans_le hQ
  refine le_trans ?_ (scaledMassLog n M bits
    (le_add_of_nonneg_right hP) (le_add_of_nonneg_right hB) hQ hη ht hr)
  apply Real.log_le_log (by positivity)
  gcongr <;> linarith

end Q484.ChartFull

