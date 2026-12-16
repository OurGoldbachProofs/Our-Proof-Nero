import Mathlib

namespace Q484.Scales
open Real

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem upper_tolerance {u : ℕ} {D z : ℝ} (hu : 8 ≤ u)
    (hD : 4 * (u : ℝ)^102 ≤ D) (hz : z ≤ (u : ℝ)^102) :
    let tol := (2 : ℝ)^(-((u : ℝ)^350))
    tol < 1 ∧ (3 / log 2) * tol + D⁻¹ < 1 ∧ ((3 / log 2) * tol + D⁻¹)*z ≤ 1 := by
  intro tol
  have h : (8 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ u := by linarith only [h]
  have hx : (1 : ℝ) ≤ (u : ℝ)^102 := one_le_pow₀ h1
  have hp : (0 : ℝ) < (u : ℝ)^102 := by linarith
  have hd : 0 < D := by linarith
  have hl : 1/2 ≤ log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    norm_num at ht
    linarith
  have hc : 3 / log 2 ≤ 6 := (div_le_iff₀ (by linarith only [hl] : 0 < log 2)).mpr (by linarith only [hl])
  have hb : 24 * (u : ℝ)^102 ≤ (2 : ℝ)^((u : ℝ)^350) := by
    have hs : (24 : ℝ) ≤ (u : ℝ)^2 := by nlinarith
    calc
      _ ≤ (u : ℝ)^2 * (u : ℝ)^102 := mul_le_mul_of_nonneg_right hs hp.le
      _ ≤ (u : ℝ)^350 := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := by
        rw [← Nat.cast_pow, Real.rpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self (n := u^350)).le
  have ht : 0 < tol := by unfold tol; positivity
  have ht' : 24 * (u : ℝ)^102 * tol ≤ 1 := by
    unfold tol
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hb
  have hd' : 4 * (u : ℝ)^102 * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hd).mpr hD
  have hpos : 0 ≤ (3 / log 2) * tol + D⁻¹ := by
    have : 0 < log 2 := by linarith only [hl]
    positivity
  have hbound : ((3 / log 2) * tol + D⁻¹)*(u : ℝ)^102 ≤ 1/2 := by
    linarith only [ht', hd', mul_le_mul_of_nonneg_right hc (mul_pos ht hp).le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hx ht.le],
    by linarith [mul_le_mul_of_nonneg_left hx hpos],
    (mul_le_mul_of_nonneg_left hz hpos).trans (by linarith)⟩

end Q484.Scales
