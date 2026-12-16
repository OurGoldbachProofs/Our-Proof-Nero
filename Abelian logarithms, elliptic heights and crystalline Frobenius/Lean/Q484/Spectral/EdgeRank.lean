import Mathlib

namespace Q484.Spectral
open Real

/- Paper lines 4840–4850. The factor two accounts for stacking both
bit slices. Neither rank nor either cardinality needs to be positive. -/
set_option maxRecDepth 4096 in
theorem edgeRank {C H : Type*} [Fintype C] [Fintype H]
    (A B : Matrix (C × H) (C × H) ℂ) {U c h : ℝ} (hU : 0 < U)
    (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    ((A.rank + B.rank : ℕ) : ℝ) ≤ exp ((1+c+h-500*(log U/log 2))*log 2) := by
  have hlog : log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : (1+c+h-500*(log U/log 2))*log 2 =
      log 2 + c * log 2 + h * log 2 - log (U^500) := by
    rw [Real.log_pow]
    push_cast
    field_simp
    <;> ring
  rw [Nat.cast_add, he, exp_sub, exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 2),
    exp_log (pow_pos hU 500), div_eq_mul_inv]
  calc
    _ ≤ 2 * ((Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) := by
      rw [two_mul]
      exact add_le_add hA hB
    _ ≤ 2 * (exp (c * log 2) * exp (h * log 2) * (U^500)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul hc hh (by positivity) (exp_pos _).le)
          (by positivity)) (by norm_num)
    _ = _ := by ring

end Q484.Spectral
