import Mathlib

namespace Q484.Scales

theorem label_count_le (d w y Λ : ℕ) (hy : 2 ≤ y) (hΛ : Λ ≤ 2 ^ (y ^ 2)) :
    (2 * Λ + 1) ^ d * Λ ^ w ≤ 2 ^ (y ^ 2 * (3 * d + w)) := by
  have hbase : 2 * Λ + 1 ≤ 2 ^ (y ^ 2 * 3) := by
    have hs : 1 ≤ y ^ 2 := by nlinarith
    have hp : 0 < (2 : ℕ) ^ (y ^ 2) := by positivity
    calc
      _ ≤ 2 ^ (y ^ 2) * 2 ^ 2 := by omega
      _ = 2 ^ (y ^ 2 + 2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ (y ^ 2 * 3)) ^ d * (2 ^ (y ^ 2)) ^ w :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase d) (Nat.pow_le_pow_left hΛ w)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_add, ← Nat.mul_assoc]

theorem label_square_le_quotient (d w y Λ m : ℕ) (hy : 2 ≤ y)
    (hpos : 0 < Λ) (hΛ : Λ ≤ 2 ^ (y ^ 2))
    (hm : 2 ^ (y ^ 2 * (6 * d + 2 * w + 4)) ≤ m) :
    ((2 * Λ + 1) ^ d) ^ 2 * 2 ^ (y ^ 2) ≤ m / Λ ^ w := by
  apply (Nat.le_div_iff_mul_le (pow_pos hpos w)).2
  calc
    _ = (2 * Λ + 1) ^ (d * 2) * Λ ^ w * 2 ^ (y ^ 2) := by
      rw [pow_mul, mul_right_comm]
    _ ≤ 2 ^ (y ^ 2 * (3 * (d * 2) + w)) * 2 ^ (y ^ 2) :=
      Nat.mul_le_mul_right _ (label_count_le (d * 2) w y Λ hy hΛ)
    _ ≤ 2 ^ (y ^ 2 * (6 * d + 2 * w + 4)) := by
      rw [← pow_add, ← Nat.mul_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ m := hm

end Q484.Scales
