import Mathlib

namespace Q484.AddChange

theorem logFinite {b g r m n : ℝ} (d : ℕ) (hb : b ≤ m) (hg : g ≤ m)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) (hb0 : 0 ≤ b) :
    b * (max r (g * n)) ^ d ≤ Real.exp (Real.log m +
      (d : ℝ) * (Real.log r + (Real.log m + Real.log n))) := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le hm
  have hs := zero_lt_one.trans_le hn
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add, Real.exp_add,
    Real.exp_log hp, Real.exp_log hq, Real.exp_log hs]
  have hu : max r (g * n) ≤ r * (m * n) := by
    refine max_le (le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le hm hn)) ?_
    exact (mul_le_mul_of_nonneg_right hg hs.le).trans
      (le_mul_of_one_le_left (mul_pos hq hs).le hr)
  have hnmax := hp.le.trans (le_max_left r (g * n))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnmax hu d) hb0).trans
    (mul_le_mul_of_nonneg_right hb (pow_nonneg (hnmax.trans hu) d))

theorem logComplex (C H r : ℝ) (d : ℕ) (hc : 1 ≤ C) (hh : 1 ≤ H) (hr : 1 ≤ r) :
    C * (max r H) ^ d ≤ Real.exp ((Real.log C + d * Real.log H) + d * Real.log r) := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le hh
  have hs := zero_lt_one.trans_le hc
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hp, Real.exp_log hq, Real.exp_log hs, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.le.trans (le_max_left r H))
    (max_le (le_mul_of_one_le_left hp.le hh) (le_mul_of_one_le_right hq.le hr)) d) hs.le

end Q484.AddChange
