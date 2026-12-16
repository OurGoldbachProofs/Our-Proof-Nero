import Q484.Upper.RawCosetHeight
namespace Q484.Upper

theorem rawBasisHeight {n m : ℕ} {v a b R z : ℝ}
    (hr : 3 ≤ R) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : (n:ℝ) ≤ (2:ℝ)^(m*R^z))
    (hv' : v ≤ (2:ℝ)^(m*R^z)) (ha' : a ≤ (2:ℝ)^(m*R^z))
    (hb' : b ≤ (2:ℝ)^(m*R^z)) :
    (n:ℝ)*(v*b) ≤ (2:ℝ)^(m*R^(z+1)) ∧
    (n:ℝ)*(b*a) ≤ (2:ℝ)^(m*R^(z+1)) := by
  have hR : 0 < R := by linarith
  have ht : (2:ℝ)^(m*R^z)*((2:ℝ)^(m*R^z)*2^(m*R^z)) ≤ 2^(m*R^(z+1)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_add hR, Real.rpow_one]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)*R^z by positivity)]
  constructor
  · exact le_trans (mul_le_mul hn (mul_le_mul hv' hb' hb (by positivity)) (by positivity) (by positivity)) ht
  · exact le_trans (mul_le_mul hn (mul_le_mul hb' ha' ha (by positivity)) (by positivity) (by positivity)) ht

end Q484.Upper
