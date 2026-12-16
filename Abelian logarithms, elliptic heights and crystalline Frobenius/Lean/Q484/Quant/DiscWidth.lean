import Q484.Smooth.GridCard

namespace Q484.Quant
open Q484.Smooth Real

theorem disc_width_of_card {b width U : ℕ} (hw : 0 < width)
    (h : 2^b * width ≤ 2^(U/2)) :
    b ≤ U ∧ 0 < width ∧ width ≤ 2^U ∧
      3 * (b:ℝ) + 2 * (log width / log 2) ≤ 2 * U := by
  have hp : 0 < (width : ℝ) := by exact_mod_cast hw
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^b * width)
    (show (2 : ℝ)^b * width ≤ (2 : ℝ)^(U/2) by exact_mod_cast h)
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow] at hl
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hx : (b:ℝ) + log width / log 2 ≤ ((U/2:ℕ):ℝ) := by
    have ht : log width / log 2 ≤ ((U/2:ℕ):ℝ) - b := by
      rw [div_le_iff₀ h2]
      linarith only [hl]
    linarith only [ht]
  have hz : 0 ≤ log width / log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ width from hw))) h2.le
  have hh : 2 * ((U/2:ℕ):ℝ) ≤ U := by exact_mod_cast (show 2*(U/2) ≤ U by omega)
  have hb : (b:ℝ) ≤ U := by linarith
  exact ⟨by exact_mod_cast hb, hw, (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^b)).trans
    (h.trans (Nat.pow_le_pow_right (by decide) (by omega))), by linarith⟩

theorem disc_width {height rows sizeN window U : ℕ}
    (hh : 0 < height) (hn : 2^window ≤ sizeN)
    (hc : height * sizeN^rows ≤ 2^(U/2)) :
    let width := Fintype.card (sliceData height rows sizeN window)
    rows * window ≤ U ∧ 0 < width ∧ width ≤ 2^U ∧
      3 * ((rows*window:ℕ):ℝ) + 2 * (log width / log 2) ≤ 2 * U := by
  intro width
  have he : width = height * (sizeN / 2^window)^rows := by
    simp [width, sliceData, Fintype.card_fun]
  have hp : 0 < sizeN / 2^window := Nat.div_pos hn (by positivity)
  apply disc_width_of_card (by rw [he]; positivity)
  rw [he, Nat.mul_left_comm, Nat.mul_comm rows window, pow_mul, ← mul_pow]
  exact (Nat.mul_le_mul_left height (Nat.pow_le_pow_left (Nat.mul_div_le sizeN (2^window)) _)).trans hc

end Q484.Quant
