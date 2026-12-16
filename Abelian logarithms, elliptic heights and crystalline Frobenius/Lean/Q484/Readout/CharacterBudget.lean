import Mathlib

namespace Q484.Readout

theorem fwCharacterCost (j : ℕ) {B η T r W E X : ℝ}
    (hx : 1 ≤ X) (hj : (j : ℝ) ≤ X) (hb : 0 ≤ B * η⁻¹) (hb' : B * η⁻¹ ≤ X)
    (ht : 0 ≤ T) (ht' : T ≤ X) (hr : Real.exp (r * W) ≤ X)
    (he : 0 ≤ E) (he' : E ≤ X) :
    (j : ℝ) * (B * η⁻¹) * T ^ j * Real.exp (r * W) + 2 * E ^ j ≤ 3 * X ^ (j+3) := by
  have h : 0 ≤ X := zero_le_one.trans hx
  have h₁ := mul_le_mul (mul_le_mul (mul_le_mul hj hb' hb h)
    (pow_le_pow_left₀ ht ht' j) (pow_nonneg ht _) (by positivity)) hr
    (Real.exp_pos _).le (by positivity)
  have h₂ := (pow_le_pow_left₀ he he' j).trans (pow_le_pow_right₀ hx (Nat.le_add_right j 3))
  rw [pow_add] at h₂ ⊢
  linarith

theorem characterDegree {p D d M j : ℕ}
    (hp : p ≤ j * (D + d * (M + 1) + 1 + 1) + M) :
    p + M ≤ (j * (D + d + 2) + 2) * (M + 1) := by
  nlinarith [Nat.zero_le (j * D * M), Nat.zero_le (j * M)]

private theorem half_budget {x : ℝ} {s t n : ℕ} (h : x ≤ 2 ^ s)
    (hn : s + t + 1 ≤ n) :
    x * (1 / 2 : ℝ)^n ≤ (1 / 2 : ℝ)^t / 2 := by
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (1/2 : ℝ)^n)).trans
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hn)
    (by positivity : (0 : ℝ) ≤ 2^s)).trans
  rw [pow_succ, pow_add, one_div, inv_pow, inv_pow]
  exact le_of_eq (by field_simp)

theorem characterBudget (δ : ℂ) (W H A : ℝ) (D k M bits s b t : ℕ)
    (hd : ‖δ‖ * W ≤ (s : ℝ)) (hs : 8 * s ≤ M)
    (hh : H ≤ 2 ^ s) (ha : A ≤ 2 ^ s) (he : Real.exp (‖δ‖ * W) ≤ 2 ^ s)
    (hm : s + s + 2 + t + 1 ≤ M)
    (hw : ((D : ℝ) + 1)^k * W^D ≤ 2^b) (hbits : b + 1 + t + 1 ≤ bits) :
    8 * (‖δ‖ * W) ≤ (M : ℝ) ∧
    2 / (2 : ℝ)^bits * (((D : ℝ) + 1)^k * W^D) +
      (H * Real.exp (‖δ‖ * W) + 2 * A) * (1 / 2 : ℝ)^M ≤ (1 / 2 : ℝ)^t := by
  refine ⟨(mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 8)).trans
    (by exact_mod_cast hs), ?_⟩
  have h₁ : 2 * (((D : ℝ) + 1)^k * W^D) ≤ 2^(b+1) := by
    rw [pow_succ]
    linarith
  have h₂ : H * Real.exp (‖δ‖ * W) + 2 * A ≤ 2^(s+s+2) := by
    have h₃ := mul_le_mul hh he (Real.exp_pos _).le (by positivity)
    have h₄ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)
    rw [pow_add, pow_add]
    nlinarith
  have hr := half_budget h₁ hbits
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hr
  rw [div_mul_eq_mul_div]
  exact (add_le_add hr (half_budget h₂ hm)).trans (by linarith)

end Q484.Readout
