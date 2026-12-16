import Q484.Smooth.Precision

namespace Q484.Smooth

theorem tail_scale {U : ℕ} {x : ℝ} (hu : 1024 ≤ U)
    (hx0 : 0 ≤ x) (hx : (U:ℝ)^1203 ≤ x^3) :
    1024 ≤ x ∧ 2*((U:ℝ)^400 + 2*U + 2) ≤ x := by
  have h : (1024:ℝ) ≤ U := by exact_mod_cast hu
  have ha : (U:ℝ) ≤ (U:ℝ)^400 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ U by linarith) (show 1 ≤ (400:ℕ) by decide)
  have hb : (U:ℝ)^401 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx0
    rw [← pow_mul]
    exact hx
  rw [pow_succ] at hb
  have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ (U:ℝ)^400 by positivity)
  constructor <;> linarith

theorem precision_scale {U m R C T : ℕ} (hu : 4 ≤ U) (hm : 1 ≤ m)
    (hr : U^400 ≤ R) (hc : 1 ≤ C) (ht : C+3 ≤ T) :
    (2 : ℝ)^(U + (U*U + U + (m*R^C)*U)) / 2^(m*R^T) ≤ 1 / 2^(U^400 + 1) := by
  have ha : U ≤ R := (Nat.le_self_pow (by decide : 400 ≠ 0) U).trans hr
  have hb : R ≤ R^C := Nat.le_self_pow (by omega) R
  refine precision_budget hu (hr.trans (hb.trans (Nat.le_mul_of_pos_left _ hm))) ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 3))
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) ht)

end Q484.Smooth


