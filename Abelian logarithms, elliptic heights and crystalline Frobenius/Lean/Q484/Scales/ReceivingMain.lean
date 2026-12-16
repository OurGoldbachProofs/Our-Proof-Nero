import Mathlib

namespace Q484.Scales

theorem receiving_main {U t w : ℕ} {S ε : ℝ}
    (hu : 1024 ≤ U) (ht : t ≤ U ^ 350) (hw : w ≤ U ^ 350 + 2)
    (hs : S ≤ (2 : ℝ) ^ (U ^ 200)) (he : 0 ≤ ε)
    (he' : ε ≤ (2 : ℝ) ^ U / 2 ^ (U ^ 400)) :
    S * (t * ε * (1 + ε) ^ t) ≤ 1 / (2 : ℝ) ^ w := by
  have hu1 : 1 ≤ U := by omega
  have ha : U ≤ U ^ 350 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hu1 (show 1 ≤ 350 by decide)
  have hb : U ^ 200 ≤ U ^ 350 := Nat.pow_le_pow_right hu1 (by decide)
  have hc : 6 * U ^ 350 ≤ U ^ 400 := by
    calc
      _ ≤ U * U ^ 350 := Nat.mul_le_mul_right _ (by omega)
      _ = U ^ 351 := by rw [mul_comm, pow_succ U 350]
      _ ≤ _ := Nat.pow_le_pow_right hu1 (by decide)
  have hpow : U ^ 200 + (t + U + t) + w ≤ U ^ 400 := by omega
  have htwo : (1 : ℝ) ≤ 2 := by norm_num
  have he1 : ε ≤ 1 := he'.trans ((div_le_one (by positivity)).mpr
    (pow_le_pow_right₀ htwo (by omega)))
  have ht' : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  calc
    _ ≤ (2 : ℝ) ^ (U ^ 200) * (t * ε * (1 + ε) ^ t) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ (2 : ℝ) ^ (U ^ 200) * (2 ^ t * (2 ^ U / 2 ^ (U ^ 400)) * 2 ^ t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul ht' he' he (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ w)).mpr
      rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity), one_mul]
      simpa only [pow_add] using pow_le_pow_right₀ htwo hpow

end Q484.Scales
