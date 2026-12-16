import Q484.Scales.Absorption

namespace Q484.Stopping
open Q484.Scales Filter

theorem target_scale {m D : ℕ → ℕ} (h : PaperScale m D) (a : ℝ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, m i ≤ 2*n →
      2 * ((2:ℝ)^(n^5))⁻¹ * 2^((m i)^3) ≤
        (2:ℝ)^(-4 * precision a (m i) (D i)) / 2 := by
  filter_upwards [h.precision_square a 0, h.m_top.eventually (eventually_ge_atTop 12)]
    with i hp hm
  intro n hn
  have hp' : precision a (m i) (D i) ≤ (m i:ℝ)^2 := by simpa using hp
  have hn6 : 6 ≤ n := by omega
  have hsize : 2 + (m i)^3 + 4 * (m i)^2 ≤ n^5 := by
    have h2 := Nat.pow_le_pow_left hn 2
    have h3 := Nat.pow_le_pow_left hn 3
    have h23 : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : 1 ≤ n^3 := one_le_pow₀ (by omega : 1 ≤ n)
    have h5 := Nat.mul_le_mul_right (n^3) (Nat.pow_le_pow_left hn6 2)
    linarith only [h2, h3, h23, h1, h5]
  have hreal : 2 + (m i:ℝ)^3 + 4 * (m i:ℝ)^2 ≤ (n:ℝ)^5 := by exact_mod_cast hsize
  have hpos : (0:ℝ) < 2 := by norm_num
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = (2:ℝ)^(1 + -((n:ℝ)^5) + (m i:ℝ)^3 + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_add hpos,
        Real.rpow_neg hpos.le, Real.rpow_one, ← Nat.cast_pow, ← Nat.cast_pow,
        Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hreal, hp'])

end Q484.Stopping
