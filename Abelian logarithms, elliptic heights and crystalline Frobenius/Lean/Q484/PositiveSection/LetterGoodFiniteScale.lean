import Mathlib

namespace Q484.PositiveSection

theorem letterGoodFiniteScale (p e d a b₀ J bits : ℕ) (hp : 0 < p) (hb : 0 < b₀) :
    ((p : ℝ)^e)^d * ((((p : ℝ)^e)^a * b₀)^J * J.factorial) * 2^bits ≤
      (2 : ℝ)^((((d : ℝ) + a * (J : ℝ)) * e * Real.log p +
        J * Real.log b₀ + J * Real.log J) / Real.log 2 + bits) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hfac : Real.log (J.factorial : ℝ) ≤ J * Real.log J := by
    rw [← Real.log_pow]
    exact Real.log_le_log hj (by exact_mod_cast Nat.factorial_le_pow J)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ ht.ne']
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [hfac]

end Q484.PositiveSection
