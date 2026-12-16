import Q484.Local.GroupArch

namespace Q484.Local

/-- The two interpolation bounds in `group_arch_bounds` both use (T+1)^c.
Substitution into the infinite-place estimate gives a uniform polynomial
loss in the group length (common right correction, lines 939–942). -/
theorem groupRank_arch_simplify (T c : ℕ) (a : ℝ) (ht : 1 ≤ T) (ha : 0 ≤ a) :
    (2 : ℝ)^a + c * (((T : ℝ) + 1)^c * ((2 : ℝ)^a * ((T : ℝ) + 1)^c + 1)) ≤
      (2 : ℝ)^a * (2 * (T : ℝ))^(3*c+2) := by
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hbase : (2 : ℝ) ≤ 2 * (T : ℝ) := by linarith
  have hpow : 1 ≤ (2 * (T : ℝ))^c := one_le_pow₀ (by linarith)
  have hX : ((T : ℝ) + 1)^c ≤ (2 * (T : ℝ))^c :=
    pow_le_pow_left₀ (by positivity) (by linarith) c
  have hc : (c : ℝ) ≤ (2 * (T : ℝ))^c := by
    have h : (c : ℝ) ≤ (2 : ℝ)^c := by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le
    exact h.trans (pow_le_pow_left₀ (by norm_num) hbase c)
  have hA : 1 ≤ (2 : ℝ)^a := Real.one_le_rpow (by norm_num) ha
  have hunit : 1 ≤ (2 : ℝ)^a * (2 * (T : ℝ))^c := one_le_mul_of_one_le_of_one_le hA hpow
  have hfirst : (2 : ℝ)^a ≤ (2 : ℝ)^a * ((2 * (T : ℝ))^c)^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hpow)
  calc
    _ ≤ (2 : ℝ)^a * ((2 * (T : ℝ))^c)^3 +
        (2 * (T : ℝ))^c * ((2 * (T : ℝ))^c *
          ((2 : ℝ)^a * (2 * (T : ℝ))^c + (2 : ℝ)^a * (2 * (T : ℝ))^c)) := by
      exact add_le_add hfirst (mul_le_mul hc
        (mul_le_mul hX (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity)) hunit)
          (by positivity) (by positivity)) (by positivity) (by positivity))
    _ = (2 : ℝ)^a * ((2 * (T : ℝ))^c)^3 * 3 := by ring
    _ ≤ (2 : ℝ)^a * ((2 * (T : ℝ))^c)^3 * (2 * (T : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (by norm_num : (3 : ℝ) ≤ 2^2)
        (pow_le_pow_left₀ (by norm_num) hbase 2)
    _ = _ := by rw [pow_add, Nat.mul_comm 3 c, pow_mul, mul_assoc]

end Q484.Local
