import Q484.Smooth.SimplexInterpolationNorm

namespace Q484.Stopping
open Q484.Smooth

theorem target_simplex_loss {d J : ℕ} {B H : ℝ} (hb : 1 ≤ B) (hh : 0 ≤ H)
    (h1 : (J:ℝ)+d+1+J ≤ Real.exp H) (h2 : (d:ℝ)*B+B+1 ≤ Real.exp H) :
    simplexLoss d J B ≤ Real.exp (3*J*H) := by
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have h3 : (J:ℝ)+1 ≤ Real.exp H := by
    linarith only [h1, Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) d]
  have hp := pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hh) (Nat.sub_le J 1)
  unfold simplexLoss
  calc
    _ ≤ Real.exp H ^ J * Real.exp H ^ J * Real.exp H ^ J :=
      mul_le_mul (mul_le_mul ((pow_le_pow_left₀ (by positivity) h1 (J-1)).trans hp)
        ((pow_le_pow_left₀ (by positivity) h2 (J-1)).trans hp) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) h3 J) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Q484.Stopping
