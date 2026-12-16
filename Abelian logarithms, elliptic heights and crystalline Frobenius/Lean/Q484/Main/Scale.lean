import Mathlib

namespace Q484.Main

/-- Absorb the losses of the rational readout at the entire range of levels,
with an explicit threshold depending only on the polynomial exponent. -/
theorem level_exponents {n m d : ℕ} (hn : 32 ≤ n) (hm : m ≤ 2*n) (hd : d ≤ n) :
    3 + m * d * 6 + m ^ 4 ≤ n ^ 5 := by
  have h1 : 1 ≤ n := by omega
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right h1 (by decide)
  have h3 : 1 ≤ n ^ 4 := one_le_pow₀ h1
  calc
    _ ≤ 3 + 2*n*n*6 + (2*n)^4 := by gcongr
    _ = 3 + 12*n^2 + 16*n^4 := by ring
    _ ≤ 32 * n ^ 4 := by omega
    _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem level_accuracy {n m d : ℕ} {M ε : ℝ} (hn : 32 ≤ n) (hnm : n ≤ m)
    (hm : m ≤ 2*n) (hd : d ≤ n) (hM : 1 ≤ M) (hg : M ≤ (m : ℝ)^d)
    (hε : 0 ≤ ε) (he : ε ≤ ((2:ℝ)^(n^5))⁻¹) :
    M ^ 3 * ε < 1 ∧ 6 * M ^ 6 * ε ≤ ((2:ℝ)^(m^4))⁻¹ := by
  have hpos : 0 < M := by linarith
  have hbase : (m : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hcost : 6 * M ^ 6 * 2^(m^4) ≤ (2:ℝ)^(n^5) := by
    have h6 : (6:ℝ) ≤ 2^3 := by norm_num
    calc
      _ ≤ 2^3 * (((2:ℝ)^m)^d)^6 * 2^(m^4) := by
        have hmg : M ≤ ((2:ℝ)^m)^d := hg.trans (by gcongr)
        gcongr
      _ = (2:ℝ)^(3 + m * d * 6 + m^4) := by rw [pow_add, pow_add, pow_mul, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (level_exponents hn hm hd)
  have hbound : 6 * M ^ 6 * ε ≤ ((2:ℝ)^(m^4))⁻¹ := by
    calc
      _ ≤ 6 * M ^ 6 * ((2:ℝ)^(n^5))⁻¹ := by gcongr
      _ ≤ _ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hcost
  refine ⟨?_, hbound⟩
  calc
    _ ≤ 6 * M ^ 6 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      exact (pow_le_pow_right₀ hM (show 3 ≤ 6 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ _ := hbound
    _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num)
      (pow_ne_zero 4 (show m ≠ 0 by omega)))

end Q484.Main
