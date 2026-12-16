import Q484.Upper.NodeEnvelope

namespace Q484.Quant

private theorem wordStationBound {U M T bits r : ℕ} {c B : ℝ}
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hs : c * B ≤ 2^T) :
    c * ((1 + 2 / (2 : ℝ)^bits) * B) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)
      ≤ (2 : ℝ)^(3*U+2*M+T+4) := by
  have h : 2 / (2 : ℝ)^bits ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  have h1 : 1 + 2 / (2 : ℝ)^bits ≤ 2 := by linarith
  have h2 : (2 : ℝ)^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits ≤ 2^(2*U+2*M+T+1+1) := by
    rw [pow_succ _ (2*U+2*M+T+1)]
    linarith [show (1 : ℝ) ≤ 2^(2*U+2*M+T+1) from one_le_pow₀ (by norm_num)]
  have h3 : (r : ℝ) ≤ 2^U := by exact_mod_cast hr
  have h4 : c * ((1 + 2 / (2 : ℝ)^bits) * B) ≤ 2^(3*U+2*M+T+3) := by
    rw [mul_left_comm]
    refine (mul_le_mul h1 hs (by positivity) (by norm_num)).trans ?_
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 := mul_le_mul (mul_le_mul h3 h1 (by positivity) (by positivity)) h2
    (by positivity) (by positivity)
  rw [← pow_succ, ← pow_add, show U+1+(2*U+2*M+T+1+1) = 3*U+2*M+T+3 by omega] at h5
  rw [pow_succ _ (3*U+2*M+T+3)]
  linarith only [h4, h5]

set_option maxHeartbeats 1200000 in
theorem word_main_bound {U M T bits r n dim w : ℕ} {B W : ℝ}
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hd : dim ≤ 2^U)
    (hB : 0 ≤ B) (hs : (w : ℝ) * B ≤ 2^T)
    (hW : ((U + U*(n+1) + (M+1)*2 + (3*U+2*M+T+4)*n + 1 : ℕ) : ℝ) ≤ W) :
    max 1 ((dim : ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      ((w : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^n)
      ≤ (2 : ℝ)^W := by
  have hd' : (dim : ℝ) ≤ 2^U := by exact_mod_cast hd
  have hm : 2^M + 2 / (2 : ℝ)^bits ≤ 2^(M+1) := by
    have h : 2 / (2 : ℝ)^bits ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
    rw [pow_succ]
    linarith [show (1 : ℝ) ≤ 2^M from one_le_pow₀ (by norm_num)]
  have ha := wordStationBound (M := M) hb hr (Nat.cast_nonneg _) hB hs
  have hsum : ((U*(n+1) + (M+1)*2 + (3*U+2*M+T+4)*n : ℕ) : ℝ) ≤ W := by
    exact le_trans (Nat.cast_le.mpr (by omega)) hW
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hsum)
  rw [Real.rpow_natCast]
  refine max_le (one_le_pow₀ (by norm_num)) ?_
  rw [pow_add _ (U*(n+1)+(M+1)*2), pow_add _ (U*(n+1)),
    pow_mul _ U (n+1), pow_mul _ (M+1) 2, pow_mul _ (3*U+2*M+T+4) n]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hd' _)
    (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)

end Q484.Quant
