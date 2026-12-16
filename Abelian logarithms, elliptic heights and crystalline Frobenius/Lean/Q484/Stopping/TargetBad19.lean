import Mathlib

namespace Q484.Stopping

theorem target_bad_half19 {x : ℝ} {bad size rows : ℕ} (hx : 8 ≤ x)
    (h : bad * ⌊x⌋₊ ^ 40 ≤ 2 * size) (hr : rows ≤ ⌈x⌉₊^2) :
    (2 * ⌈x⌉₊^19) * (rows * bad) ≤ size := by
  have hf : 8 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hc : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have he : 4 * ⌈x⌉₊ ^ 21 ≤ ⌊x⌋₊ ^ 40 := by
    refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
      (show ⌈x⌉₊ ≤ 2 * ⌊x⌋₊ by omega) 21)).trans ?_
    rw [mul_pow, ← mul_assoc, show 40 = 19 + 21 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 * 2^21 ≤ 8^19 by decide).trans
      (Nat.pow_le_pow_left hf 19))
  have ht := (Nat.mul_le_mul_left bad he).trans h
  rw [mul_left_comm] at ht
  calc
    _ ≤ (2 * ⌈x⌉₊^19) * (⌈x⌉₊^2 * bad) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = 2 * (bad * ⌈x⌉₊^21) := by ring
    _ ≤ size := by omega

end Q484.Stopping
