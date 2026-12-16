import Mathlib

namespace Q484.MovingCompare

theorem orbit_small {r u M T bits wave : ℕ} {W δ : ℝ}
    (hu : 1 ≤ u) (hbits : r+u+(2*u+2*M+T+1)+4 ≤ bits)
    (hW : W ≤ (T:ℝ)) (hwave : wave ≤ 2^u)
    (hδ : δ ≤ 1 / (2:ℝ)^(r+u+2)) :
    (wave:ℝ) * (δ + (2 / (2:ℝ)^bits) * (2:ℝ)^W) ≤ 1 / (2:ℝ)^(r+1) := by
  have hT : (2:ℝ)^W ≤ (2:ℝ)^T := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW
  have hround : (2 / (2:ℝ)^bits) * (2:ℝ)^W ≤ 1 / (2:ℝ)^(r+u+2) := by
    refine (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 / (2:ℝ)^bits)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw : (wave:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast hwave
  refine (mul_le_mul_of_nonneg_left (add_le_add hδ hround)
    (by positivity : 0 ≤ (wave:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  rw [show r+u+2 = r+1+u+1 by omega, pow_succ, pow_add]
  exact le_of_eq (by field_simp <;> ring)

end Q484.MovingCompare
