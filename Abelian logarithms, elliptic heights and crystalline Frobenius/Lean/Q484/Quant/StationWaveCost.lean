import Q484.Quant.LocalStationsEnvelope

namespace Q484.Quant
open Q484.Local NumberField

private theorem wave_ceil_log {x y p : ℝ} (hp : 1 < p) (hy : 0 ≤ y) (hx : x ≤ y) :
    (⌈x / (Real.log p / Real.log 2)⌉₊ : ℝ) * Real.log p ≤ y + Real.log p := by
  have h := Real.log_pos hp
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu := Nat.ceil_mono (div_le_div_of_nonneg_right hx (div_pos h ht).le)
  have hv := (Nat.cast_le (α := ℝ)).mpr hu
  refine (mul_le_mul_of_nonneg_right (hv.trans
    (Nat.ceil_lt_add_one (by positivity)).le) h.le).trans ?_
  rw [add_mul, one_mul, div_div_eq_mul_div, div_mul_cancel₀ _ h.ne']
  exact add_le_add (mul_le_of_le_one_right hy (by linarith [Real.log_two_lt_d9])) le_rfl

set_option maxHeartbeats 800000 in
theorem station_wave_cost {F I : Type} [Field F] [NumberField F] [Fintype I]
    {p block rawBits rows : ℕ} {L H P A Hbudget : ℝ}
    (hp : 1 < p) (hL : 1 ≤ L) (hb : (rawBits : ℝ) ≤ L) (hh : Hbudget ≤ L)
    (hf : Real.log ((block.factorial : ℝ) ^ rows) ≤ L) (ha : A ≤ L)
    (hH : H ≤ L) (ht : ballThreshold F ≤ L) (hi : Real.log (Fintype.card I : ℝ) ≤ L)
    (hP : P ≤ L) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    (rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ rows) / Real.log 2 + A) * Real.log 2 +
      (2 * (e : ℝ) * Real.log p + Real.log (max 1
        ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
      Real.log 2 ≤ (100 + 8 * Real.log p) * L := by
  intro e m
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hpos := Real.log_pos hp'
  have hp0 : (0:ℝ) < p := by linarith
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL0 : 0 ≤ L := by linarith
  have hraw : (rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ rows) / Real.log 2 + A) *
      Real.log 2 ≤ 4 * L := by
    simp only [add_mul, div_mul_cancel₀ _ h2.ne']
    have h := mul_le_of_le_one_right hL0 (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    linarith only [hf, h, mul_le_mul_of_nonneg_right hb h2.le,
      mul_le_mul_of_nonneg_right hh h2.le, mul_le_mul_of_nonneg_right ha h2.le]
  have he : (e:ℝ) * Real.log p ≤ L + Real.log p := wave_ceil_log hp' hL0 hH
  have hm : (m:ℝ) * Real.log p ≤ 42*L + 4*Real.log p := by
    unfold m
    push_cast
    linarith only [he, wave_ceil_log hp' (show 0 ≤ 40 * L by positivity)
      (show 40 * P ≤ 40 * L by linarith)]
  have hpl := mul_le_mul_of_nonneg_left hL hpos.le
  rw [max_def]
  split
  · rename_i hgt
    have hn : (Fintype.card I:ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hgt
      linarith
    rw [Real.log_pow] at hraw
    rw [Real.log_pow, Real.log_mul hn (by positivity), Real.log_pow, Real.log_div (by positivity)
      (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow, Real.log_pow]
    norm_num
    linarith only [hraw, hi, ht, hm, hpl, hL, Real.log_two_lt_d9]
  · rw [Real.log_one]
    linarith only [hraw, he, hpl, hL, Real.log_two_lt_d9, hpos]

end Q484.Quant
