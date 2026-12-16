import Mathlib

namespace Q484.PositiveSection

theorem variableRound (m d : ℕ) (R : ℝ) (hm : 1 ≤ m) (hr : 256 ≤ R) :
    (1/2:ℝ)^(⌈(m:ℝ)*R^((d+1:ℕ):ℝ)⌉₊/8) ≤ (2:ℝ)^(-(m:ℝ)*R^((d:ℝ)+1/2)) := by
  let M := ⌈(m:ℝ)*R^((d+1:ℕ):ℝ)⌉₊
  have hR : 1 ≤ R := by linarith
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hhalf : 16 ≤ R^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hpos.le).mpr (by norm_num; exact hr)
  have h1 : 1 ≤ (m:ℝ)*R^((d:ℝ)+1/2) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow hR (by positivity))
  have hbig : (m:ℝ)*R^((d:ℝ)+1/2)*16 ≤ (M:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hhalf (zero_le_one.trans h1)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hpos,
      show (d:ℝ) + 1/2 + 1/2 = ((d+1:ℕ):ℝ) by push_cast; ring]
    exact Nat.le_ceil _
  have hdiv : (M:ℝ) ≤ 8*((M/8:ℕ):ℝ)+7 := by
    exact_mod_cast (show M ≤ 8*(M/8)+7 by omega)
  change (1/2:ℝ)^(M/8) ≤ _
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

#print axioms variableRound
end Q484.PositiveSection
