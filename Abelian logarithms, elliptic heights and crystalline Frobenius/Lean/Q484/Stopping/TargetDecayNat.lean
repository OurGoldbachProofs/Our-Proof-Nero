import Mathlib

namespace Q484.Stopping

theorem target_decay_nat {m n d₀ : ℕ} {P H R Q : ℝ} (hm : 1 ≤ (m:ℝ))
    (hp : (m:ℝ) ≤ P) (hr : 32 ≤ R) (hd : 3 ≤ d₀) (hh : 2*H+2 ≤ P*R)
    (hn : (n:ℝ) ≤ R^2) (hq : 3*Q ≤ P*R^d₀) :
    (2*H+2)*n + 3*Q ≤ ((⌈P*R^((d₀+1:ℕ):ℝ)⌉₊/4 : ℕ):ℝ) := by
  rw [Real.rpow_natCast]
  have hp1 : 1 ≤ P := hm.trans hp
  have hp0 : 0 ≤ P := zero_le_one.trans hp1
  have hr1 : 1 ≤ R := by linarith
  have hprod := (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_left hn (mul_nonneg hp0 (zero_le_one.trans hr1)))
  have hsmall := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 (n := 3)) hp0
  have hmid := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hd) hp0
  have hlarge := mul_le_mul_of_nonneg_left hr
    (mul_nonneg hp0 (pow_nonneg (zero_le_one.trans hr1) d₀))
  have hpow := Nat.le_ceil (P * R^(d₀+1))
  have hdiv (N : ℕ) : (N:ℝ) ≤ 4 * ((N/4:ℕ):ℝ) + 3 := by
    exact_mod_cast (show N ≤ 4 * (N/4) + 3 by omega)
  have hbound := hpow.trans (hdiv _)
  conv_lhs at hbound => rw [pow_succ]
  linarith only [hp1, hprod, hsmall, hmid, hlarge, hq, hbound]

end Q484.Stopping
