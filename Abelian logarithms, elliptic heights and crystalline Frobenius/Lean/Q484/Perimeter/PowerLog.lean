import Mathlib

namespace Q484.Perimeter.Scalar

open Real

/-- Appendix B.2. Comparing binary and q-ary alphabets on tensor powers
determines the logarithmic price, including the one-letter case. -/
theorem log_of_power_comparison {x y : ℝ} {q : ℕ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (low : ∀ m n : ℕ, 2^m ≤ q^n → (m : ℝ) * x ≤ (n : ℝ) * y)
    (high : ∀ m n : ℕ, q^n ≤ 2^m → (n : ℝ) * y ≤ (m : ℝ) * x) :
    y = x * (Real.log q / Real.log 2) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  let r := log q / log 2
  have hr : 0 ≤ r := div_nonneg (log_nonneg hq') h₂.le
  change y = x * r
  have bound (n : ℕ) :
      (n : ℝ) * (y - x * r) ≤ x ∧ (n : ℝ) * (x * r - y) ≤ x := by
    let m := ⌊(n : ℝ) * r⌋₊
    have hl : (m : ℝ) ≤ n * r := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr)
    have hu : (n : ℝ) * r ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hpow : (2 : ℝ)^m ≤ (q : ℝ)^n := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      exact (le_div_iff₀ h₂).mp (by rw [mul_div_assoc]; exact hl)
    have hpow' : (q : ℝ)^n ≤ (2 : ℝ)^(m + 1) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact (div_le_iff₀ h₂).mp (by rw [mul_div_assoc]; exact hu)
    have h₁ := low m n (by exact_mod_cast hpow)
    have h₃ := high (m + 1) n (by exact_mod_cast hpow')
    rw [Nat.cast_add, Nat.cast_one] at h₃
    constructor
    · linarith only [h₃, mul_le_mul_of_nonneg_right hl hx]
    · linarith only [h₁, mul_le_mul_of_nonneg_right hu hx]
  have close (z : ℝ) (hz : ∀ n : ℕ, (n : ℝ) * z ≤ x) : z ≤ 0 := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (x / z)
    exact (hz n).not_gt ((div_lt_iff₀ h).mp hn)
  exact le_antisymm (sub_nonpos.mp (close _ (fun n => (bound n).1)))
    (sub_nonpos.mp (close _ (fun n => (bound n).2)))

end Q484.Perimeter.Scalar
