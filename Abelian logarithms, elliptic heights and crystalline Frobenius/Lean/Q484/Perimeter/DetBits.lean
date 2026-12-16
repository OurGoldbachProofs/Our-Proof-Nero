import Mathlib

namespace Q484.Perimeter
open Real

private theorem detRankRatio {E B d r : ℕ} (he : 0 < E)
    (hp : (2:ℝ)^(4*E*(d-r)) ≤ (1 + 1/(2:ℝ)^(3*E))^d * 2^(B*r)) :
    (d : ℝ) ≤ 2 * (1 + (B : ℝ)/E) * r := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht : 1 + 1/(2:ℝ)^(3*E) ≤ 2 := by
    have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := 3*E)
    linarith [(div_le_one (show (0:ℝ) < 2^(3*E) by positivity)).mpr h]
  have hpow : (2:ℝ)^(4*E*(d-r)) ≤ 2^(d+B*r) := by
    rw [pow_add]
    exact hp.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ht d) (by positivity))
  have hexp := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hexp
  have h := le_of_mul_le_mul_right hexp hl
  push_cast at h
  have hdiff : (d : ℝ) ≤ ((d-r : ℕ) : ℝ) + r := by
    exact_mod_cast (show d ≤ d-r+r by omega)
  have he' : (1:ℝ) ≤ E := by exact_mod_cast he
  have h₁ : (E:ℝ)*d ≤ 2*((E:ℝ)+B)*r := by
    linarith only [h, mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 4*(E:ℝ) by positivity),
      mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) d),
      show 0 ≤ (E:ℝ)*r by positivity, show 0 ≤ (B:ℝ)*r by positivity]
  have hepos : (0:ℝ) < E := by positivity
  apply (mul_le_mul_iff_right₀ hepos).mp
  convert h₁ using 1
  field_simp

/-- Explicit logarithmic rank bound in the final determinant argument. -/
theorem detRankBits {E B d r : ℕ} (hd : d = 2^E) (he : 0 < E)
    (hp : (2:ℝ)^(4*E*(d-r)) ≤ (1 + 1/(2:ℝ)^(3*E))^d * 2^(B*r)) :
    0 < r ∧ 2 * (E:ℝ) - (2 + 2 * (log (1 + (B:ℝ)/E) / log 2)) ≤
      2 * (log (r:ℝ) / log 2) := by
  have h := detRankRatio he hp
  rw [hd, Nat.cast_pow, Nat.cast_ofNat] at h
  have hr : 0 < r := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, mul_zero] at h
    exact (not_le_of_gt (by positivity)) h
  refine ⟨hr,?_⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)] at hlog
  generalize log (1 + (B:ℝ)/E) = a at hlog ⊢
  field_simp
  <;> linarith only [hlog]

end Q484.Perimeter

#print axioms Q484.Perimeter.detRankBits
