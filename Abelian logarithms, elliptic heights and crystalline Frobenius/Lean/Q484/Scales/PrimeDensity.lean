import Q484.Scales.PrimeLog
import Q484.Stopping.PrimeSupply

namespace Q484.Scales

open Filter

theorem eventually_prime_density :
    ∀ᶠ y : ℕ in atTop, (Real.log 2 / 20) * ((y : ℝ) / Real.log y) ≤
      (((Finset.Ioc y (2*y)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_prime_log, eventually_ge_atTop 512] with y h hy
  let k := ((Finset.Ioc y (2*y)).filter Nat.Prime).card
  have hpow : 2 ^ y < (2*y) ^ (10*k) := by
    by_contra! hle
    exact (lt_irrefl k) (Q484.Stopping.dyadic_supply y k hy (h k hle))
  have hreal : (2 : ℝ) ^ y < (2*y : ℝ) ^ (10*k) := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
  have hy1 : (1 : ℝ) < y := by linarith
  have hupper : Real.log (2*y) ≤ 2 * Real.log y := by
    rw [Real.log_mul (by norm_num) (by linarith : (y : ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy2]
  change _ ≤ (k : ℝ)
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos hy1)]
  linarith [mul_le_mul_of_nonneg_left hupper (show (0 : ℝ) ≤ 10 * k by positivity)]

end Q484.Scales
