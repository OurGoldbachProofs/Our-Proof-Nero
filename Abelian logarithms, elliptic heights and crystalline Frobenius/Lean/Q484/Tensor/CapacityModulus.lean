import Mathlib

namespace Q484.Tensor

private theorem capacity_exp_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x^n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

theorem capacity_modulus {m D V b k full : ℕ} {η L : ℝ}
    (hη : η ≤ 1) (hb : 0 < b) (hf : 1 ≤ full) (hk : 2 ≤ k)
    (hdm : D ≤ m) (hd : 2 ≤ D)
    (hv : Real.log (V : ℝ) ≤ (1 / 4000 : ℝ) * Real.log (D : ℝ))
    (hl : Real.exp L ≤ (D : ℝ) ^ ((η / 4) * (full : ℝ))) :
    2 * Real.exp L * (V : ℝ)^1000 ≤ (((m^k)^(b*full) : ℕ) : ℝ) := by
  have hd2 : (2 : ℝ) ≤ D := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ D := by linarith
  have hd0 : (0 : ℝ) < D := by linarith
  have hf1 : (1 : ℝ) ≤ full := by exact_mod_cast hf
  have hv' : (V : ℝ)^1000 ≤ (D : ℝ) ^ (1/4 : ℝ) := by
    by_cases hz : V = 0
    · rw [hz, Nat.cast_zero, zero_pow (by decide : (1000 : ℕ) ≠ 0)]
      exact Real.rpow_nonneg hd0.le _
    have hv0 : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [Real.rpow_def_of_pos hd0, capacity_exp_power hv0 1000]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  have hexp : 1 + η / 4 * (full : ℝ) + 1 / 4 ≤ ((2 * full : ℕ) : ℝ) := by
    push_cast
    linarith only [hf1, mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) full)]
  have hn : 2 * full ≤ k * (b * full) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right full (hk.trans (Nat.le_mul_of_pos_right k hb))
  calc
    _ ≤ (D : ℝ) * ((D : ℝ) ^ (η / 4 * (full : ℝ))) * (D : ℝ) ^ (1/4 : ℝ) :=
      mul_le_mul (mul_le_mul hd2 hl (Real.exp_pos _).le hd0.le) hv'
        (by positivity) (by positivity)
    _ = (D : ℝ) ^ (1 + η / 4 * (full : ℝ) + 1/4) := by
      rw [Real.rpow_add hd0, Real.rpow_add hd0, Real.rpow_one]
    _ ≤ (D : ℝ) ^ ((2 * full : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hexp
    _ ≤ (D : ℝ) ^ (k * (b * full)) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ hd1 hn
    _ ≤ _ := by
      rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_left₀ hd0.le (by exact_mod_cast hdm) _

end Q484.Tensor

