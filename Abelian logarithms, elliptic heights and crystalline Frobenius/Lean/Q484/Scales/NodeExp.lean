import Mathlib

namespace Q484.Scales

theorem node_exp {m N e : ℕ} {C : ℝ} (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hlarge : 1 + C ≤ (m : ℝ)) (hN : N ≤ m^e) :
    1 + (N : ℝ) * C ≤ Real.exp (((e : ℝ) + 1) * Real.log (m : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN' : (N : ℝ) ≤ (m : ℝ)^e := by exact_mod_cast hN
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log hm0]
  calc
    _ ≤ (m : ℝ)^e + (m : ℝ)^e * C :=
      add_le_add (one_le_pow₀ hm1) (mul_le_mul_of_nonneg_right hN' hC)
    _ = (m : ℝ)^e * (1 + C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)

end Q484.Scales
