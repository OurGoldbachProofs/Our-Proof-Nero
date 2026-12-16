import Q484.Quant.StationWaveEnvelope

namespace Q484.Quant
open Q484.Local Q484.Tensor Q484.Smooth

set_option maxHeartbeats 800000 in
theorem station_wave_increment {r U M T bits : ℕ} {y L : ℝ}
    (hr : r ≤ 2^U) (hb : 2*U+2*M+T+1+2 ≤ bits)
    (hw : Real.log (((waveIndices y).card : ℝ)+1) ≤ L)
    (hl : (bits : ℝ) ≤ L) :
    Real.log (((2 : ℕ)^bits)^2 : ℕ) +
      Real.log (max 1 (max (1 + 2 / (2 : ℝ)^bits)
        (max ((r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
          (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
          (2^M + 2 / (2 : ℝ)^bits)))) +
      Real.log (((waveIndices y).card : ℝ)+1) ≤ 5 * L := by
  have hp {i j : ℕ} (h : i ≤ j) : (2 : ℝ)^i ≤ 2^j :=
    pow_le_pow_right₀ (by norm_num) h
  have he : 2 / (2 : ℝ)^bits ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simpa using hp (show 1 ≤ bits by omega)
  have hA : 1 + 2 / (2 : ℝ)^bits ≤ (2 : ℝ)^1 := by norm_num; linarith
  have hd (j : ℕ) : (2 : ℝ)^j + 2 / (2 : ℝ)^bits ≤ 2^(j+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := j)]
  have hr' : (r : ℝ) ≤ (2 : ℝ)^U := by exact_mod_cast hr
  have hbnd : max 1 (max (1 + 2 / (2 : ℝ)^bits)
        (max ((r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
          (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
          (2^M + 2 / (2 : ℝ)^bits))) ≤ ((2 : ℝ)^bits)^2 := by
    rw [← pow_mul]
    refine max_le (one_le_pow₀ (by norm_num)) (max_le (hA.trans (hp (by omega)))
      (max_le ?_ ((hd M).trans (hp (by omega)))))
    refine (mul_le_mul (mul_le_mul hr' hA (by positivity) (by positivity))
      (hd (2*U+2*M+T+1)) (by positivity) (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact hp (by omega)
  have hlog : Real.log (((2 : ℝ)^bits)^2) ≤ 2 * L := by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) bits)]
  have hmax := (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hbnd).trans hlog
  push_cast
  linarith

end Q484.Quant
