import Mathlib

namespace Q484.Stopping

theorem target_passive_card {d J N n : ℕ} {H : ℝ} (hh : 0 ≤ H)
    (hJ : (J : ℝ) ≤ Real.exp H) (hN : (N : ℝ) ≤ Real.exp H) :
    (((J^d * N^d)^n : ℕ) : ℝ) ≤ Real.exp (2*d*n*H) := by
  clear hh
  push_cast
  calc
    _ ≤ (Real.exp H ^ d * Real.exp H ^ d) ^ n := by gcongr
    _ = Real.exp (2*d*n*H) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring

end Q484.Stopping
