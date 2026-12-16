import Q484.Scales.UpperError
import Q484.Scales.UpperBudget

namespace Q484.Scales

theorem upper_error_sufficient {t q : ℕ} {N V B ε P roundErr U F W : ℝ}
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hn : N ≤ (2 : ℝ)^F) (hv : V ≤ (2 : ℝ)^(U+1))
    (hb : B ≤ (2 : ℝ)^W) (ht : (t : ℝ) ≤ U^100)
    (hε : ε ≤ (2 : ℝ)^(U - U^400)) (hr : roundErr ≤ (2 : ℝ)^(-(U^380)))
    (hu : 8 ≤ U) (hf : 0 ≤ F) (hw : 0 ≤ W)
    (hq : 8 * (F + W*t + U^350) ≤ (q : ℝ)) (hp : 3 * (q : ℝ) ≤ P) :
    (t : ℝ) * V^(t-1) * ε + N * ((2 : ℝ)^(-(q : ℝ)) * B^t +
      (2 : ℝ)^(P/3) * ((t : ℝ) * B^(t-1) * (2 : ℝ)^(-P))) +
      roundErr ≤ (2 : ℝ)^(-(U^350)) := by
  have h1 : 1 ≤ U := by linarith
  have hm : ((t-1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
  have ht' : (t : ℝ) ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have h₁ : U ≤ U^350 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 350)
  have h₂ := ht.trans (pow_le_pow_right₀ h1 (by decide : 100 ≤ 350))
  have h₃ : U * (t : ℝ) ≤ U^350 := by
    apply (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ U)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have h₄ : 8 * U^350 ≤ U^380 := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ U^350)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have h₅ := h₄.trans (pow_le_pow_right₀ h1 (by decide : 380 ≤ 400))
  apply upper_error_budget hN hV hB he hn hv hb ht' hε hr
  · linarith only [h₅, h₁, h₂, h₃, hu, hm, mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ U)]
  · linarith only [hq, hf, h₁, hu, mul_nonneg hw (Nat.cast_nonneg (α := ℝ) t)]
  · linarith only [hq, hp, hf, h₁, h₂, hu, mul_le_mul_of_nonneg_left hm hw,
      mul_nonneg hw (Nat.cast_nonneg (α := ℝ) t)]
  · linarith only [h₁, h₄, hu]

theorem upperQ_precision {m D : ℕ} {a : ℝ} (hm : 0 < m) (hD : 0 < D)
    (ha : 0 < a) (h : 12 ≤ (D : ℝ) ^ (a/2)) :
    3 * (upperQ a m D : ℝ) ≤ precision a m D := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
  have hp := Real.rpow_le_rpow_of_exponent_le h1 (show a ≤ 2*a by linarith)
  unfold precision
  linarith only [(upperQ_bounds hm hD h).2, Nat.cast_nonneg (α := ℝ) (upperQ a m D),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]

end Q484.Scales
