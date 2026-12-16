import Mathlib

namespace Q484.Smooth

theorem globalShift_bad_budget {x : ℝ} {bad size : ℕ} (hx : 2 ≤ x)
    (h : bad * ⌊x⌋₊ ^ 40 ≤ 2 * size) :
    bad * ⌈x⌉₊ ^ 8 ≤ size := by
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hc : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have hb : ⌈x⌉₊ ≤ ⌊x⌋₊ ^ 2 := by
    have he := Nat.mul_le_mul_left ⌊x⌋₊ hf
    rw [pow_two]
    omega
  have he : 2 * ⌈x⌉₊ ^ 8 ≤ ⌊x⌋₊ ^ 40 := by
    refine (Nat.mul_le_mul hf (Nat.pow_le_pow_left hb 8)).trans ?_
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht := (Nat.mul_le_mul_left bad he).trans h
  rw [mul_left_comm] at ht
  omega

end Q484.Smooth
