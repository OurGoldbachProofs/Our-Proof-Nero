import Mathlib

namespace Q484.PositiveSection

theorem letterGoodFiniteLog (bits d a b₀ J : ℕ) (hb : 0 < b₀) (G : ℝ) :
    (Real.log (((2 ^ bits * b₀ ^ J * J.factorial : ℕ) : ℝ)) +
      ((d + a * J : ℕ) : ℝ) * G) / Real.log 2 ≤
      (((d : ℝ) + a * (J : ℝ)) * G + J * Real.log b₀ + J * Real.log J) /
        Real.log 2 + bits := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hfac : Real.log (J.factorial : ℝ) ≤ J * Real.log J := by
    rw [← Real.log_pow]
    exact Real.log_le_log hj (by exact_mod_cast Nat.factorial_le_pow J)
  push_cast
  rw [Real.log_mul (by positivity) hj.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, div_le_iff₀ ht, add_mul _ _ (Real.log 2),
    div_mul_cancel₀ _ ht.ne']
  linarith only [hfac]

end Q484.PositiveSection
