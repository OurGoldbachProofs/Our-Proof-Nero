import Mathlib

namespace Q484.MovingCompare

theorem orbit_round_loss {r u M T₀ bits : ℕ} {W₀ R : ℝ}
    (hr : r ≤ 2^u) (hu : (u:ℝ) ≤ W₀) (hm : (M:ℝ) ≤ W₀)
    (ht : (T₀:ℝ) ≤ 2*W₀) (hw : 1 ≤ W₀) (hR : 32 ≤ R) :
    1 ≤ (2:ℝ)^W₀ ∧ (2:ℝ)^W₀ ≤ (2:ℝ)^(W₀*R) ∧
    (r:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*u+2*M+T₀+1) + 2 / (2:ℝ)^bits)
      ≤ (2:ℝ)^(W₀*R) ∧
    (2:ℝ)^M + 2 / (2:ℝ)^bits ≤ (2:ℝ)^(W₀*R) := by
  have hwR : W₀ * 32 ≤ W₀ * R := mul_le_mul_of_nonneg_left hR (by linarith)
  have hround : 2 / (2:ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hadd (j : ℕ) : (2:ℝ)^j + 2 / (2:ℝ)^bits ≤ (2:ℝ)^(j+2) := by
    rw [pow_add]
    have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    linarith only [hround, hj]
  have hexp (j : ℕ) (hj : (j:ℝ) ≤ W₀*R) : (2:ℝ)^j ≤ (2:ℝ)^(W₀*R) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
  refine ⟨Real.one_le_rpow (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), ?_, ?_⟩
  · have hr' : (r:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast hr
    have hf : 1 + 2 / (2:ℝ)^bits ≤ (2:ℝ)^2 := by linarith
    calc
      _ ≤ (2:ℝ)^u * (2:ℝ)^2 * (2:ℝ)^(2*u+2*M+T₀+1+2) :=
        mul_le_mul (mul_le_mul hr' hf (by positivity) (by positivity))
          (hadd _) (by positivity) (by positivity)
      _ ≤ (2:ℝ)^(W₀*R) := by
        rw [← pow_add, ← pow_add]
        apply hexp
        push_cast
        linarith
  · refine (hadd M).trans (hexp _ ?_)
    push_cast
    linarith

end Q484.MovingCompare
