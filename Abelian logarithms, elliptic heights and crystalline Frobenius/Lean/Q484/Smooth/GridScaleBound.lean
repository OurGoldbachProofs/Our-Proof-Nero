import Mathlib

namespace Q484.Smooth

theorem grid_scale_bound {n U M : ℕ} {a c δ : ℝ}
    (hn : n ≤ 2 ^ U) (ha : 0 ≤ a) (ha' : a ≤ 2 ^ M)
    (hc : 0 ≤ c) (hc' : c ≤ 2 ^ M) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (n : ℝ)^2 * a * 1 * c + δ ≤ 2^(2*U+2*M+1) ∧
    a + δ ≤ 2^(2*U+2*M+1) ∧ c + δ ≤ 2^(2*U+2*M+1) := by
  have hm : (2 : ℝ)^M ≤ 2^(2*U+2*M) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod : (n : ℝ)^2 * a * 1 * c ≤ 2^(2*U+2*M) := by
    rw [mul_one, pow_add, Nat.mul_comm 2 U, Nat.mul_comm 2 M,
      pow_mul, pow_mul, sq ((2 : ℝ)^M), ← mul_assoc]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ 2^U by exact_mod_cast hn) 2
    exact mul_le_mul (mul_le_mul hsq ha' ha (by positivity)) hc' hc (by positivity)
  have hsum {z : ℝ} (hz : z ≤ 2^(2*U+2*M)) : z + δ ≤ 2^(2*U+2*M+1) := by
    rw [pow_succ (2 : ℝ) (2*U+2*M)]
    have h1 : (1 : ℝ) ≤ 2^(2*U+2*M) := one_le_pow₀ (by norm_num)
    linarith
  exact ⟨hsum hprod, hsum (ha'.trans hm), hsum (hc'.trans hm)⟩

end Q484.Smooth
