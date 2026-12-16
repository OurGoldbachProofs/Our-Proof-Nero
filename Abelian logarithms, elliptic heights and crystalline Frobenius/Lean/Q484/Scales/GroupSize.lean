import Mathlib

namespace Q484.Scales

theorem group_size (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (y t N : ℕ) (hy : 0 < y) (ht : 0 < t) (hlog : 1 ≤ Real.log y)
    (hN : c * y / Real.log y ≤ N) (hNt : 16 * t ≤ N) :
    ∃ k : ℕ, 8 * (t * k) ≤ N ∧
      0 ≤ c / (32 * t * Real.log y) ∧
      c / (32 * t * Real.log y) ≤ 1 ∧
      c / (32 * t * Real.log y) ≤ k * (1 / (2 * y : ℝ)) := by
  have hl : 0 < Real.log y := by linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
  let k := N / (8 * t)
  have hmul : 8 * t * k ≤ N := Nat.mul_div_le N (8*t)
  have hrem : N < 8 * t * k + 8 * t := by
    have h₁ := Nat.mod_add_div N (8*t)
    have h₂ := Nat.mod_lt N (show 0 < 8*t by positivity)
    dsimp [k]
    omega
  have hk : (N : ℝ) ≤ 16 * t * k := by
    have h : N ≤ 16 * t * k := by
      rw [show 16 * t * k = 2 * (8 * t * k) by ring]
      omega
    exact_mod_cast h
  refine ⟨k, by rwa [← mul_assoc], by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul ht1 hlog (by norm_num) (by positivity)
    linarith
  · have h := (div_le_iff₀ hl).mp (hN.trans hk)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end Q484.Scales
