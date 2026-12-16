import Mathlib

namespace Q484.Stopping

theorem target_bad_half {x : ℝ} {bad size rows : ℕ} (hx : 8 ≤ x)
    (h : bad * ⌊x⌋₊ ^ 40 ≤ 2 * size) (hr : rows ≤ ⌈x⌉₊^2) :
    (2 * ⌈x⌉₊^18) * (rows * bad) ≤ size := by
  have hf : 8 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hc : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have he : 4 * ⌈x⌉₊ ^ 20 ≤ ⌊x⌋₊ ^ 40 := by
    refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
      (show ⌈x⌉₊ ≤ 2 * ⌊x⌋₊ by omega) 20)).trans ?_
    rw [mul_pow, ← mul_assoc, show 40 = 20 + 20 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 * 2^20 ≤ 8^20 by decide).trans
      (Nat.pow_le_pow_left hf 20))
  have ht := (Nat.mul_le_mul_left bad he).trans h
  rw [mul_left_comm] at ht
  calc
    _ ≤ (2 * ⌈x⌉₊^18) * (⌈x⌉₊^2 * bad) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = 2 * (bad * ⌈x⌉₊^20) := by ring
    _ ≤ size := by omega

theorem target_bad {x : ℝ} {bad size rows : ℕ} (hx : 8 ≤ x)
    (h : bad * ⌊x⌋₊ ^ 40 ≤ 2 * size) (hr : rows ≤ ⌈x⌉₊^2) :
    ⌈x⌉₊^18 * (rows * bad) ≤ size := by
  have ht := target_bad_half hx h hr
  rw [mul_assoc] at ht
  omega

end Q484.Stopping
