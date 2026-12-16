import Mathlib

namespace Q484.PositiveSection

theorem variableRank (a b n cc : ℕ) (R : ℝ) (hr : 2 ≤ R) (hc : (8:ℝ)*cc ≤ R)
    (ha : (a:ℝ)*R^19 ≤ n*(1:ℝ)) (hb : (b:ℝ)*R^29 ≤ n*((8:ℝ)*cc)) :
    ((a+b:ℕ):ℝ)/n ≤ (R^18)⁻¹ := by
  have hR : 0 < R := by linarith
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero]
    positivity
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hb' : (b : ℝ)*R^19 ≤ n := by
    apply le_of_mul_le_mul_right _ hR
    calc
      _ = (b : ℝ)*R^20 := by rw [mul_assoc, ← pow_succ]
      _ ≤ (b : ℝ)*R^29 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 20 ≤ 29)) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ)*R := hb.trans (mul_le_mul_of_nonneg_left hc hn'.le)
  rw [Nat.cast_add, ← one_div, div_le_div_iff₀ hn' (by positivity), one_mul]
  apply le_of_mul_le_mul_right _ hR
  rw [mul_assoc, ← pow_succ, add_mul]
  exact (add_le_add ha hb').trans (by linarith [mul_le_mul_of_nonneg_left hr hn'.le])

end Q484.PositiveSection

#print axioms Q484.PositiveSection.variableRank
