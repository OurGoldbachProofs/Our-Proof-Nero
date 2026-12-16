import Mathlib

namespace Q484.JointCrystal
open Real Filter

variable {A B C D E F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
  [NormedAddCommGroup C] [NormedAddCommGroup D] [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem orbit_cost (m : ℕ) (t e : ℝ)
    (rate : 6*(m:ℝ)+3+((m^4:ℕ):ℝ) + 3*t + log (1 + exp (2*t)) ≤ e)
    (G : A) (U : B) (R : C) (P : D) (L : E) (x v : F)
    (hg : ‖G‖ ≤ exp t) (hu : ‖U‖ ≤ exp t) (hr : ‖R‖ ≤ exp t)
    (hp : ‖P‖ ≤ exp t) (hl : ‖L‖ ≤ exp t) (hx : ‖x-v‖ ≤ exp (-e)) :
    ‖G‖ * (‖U‖ * ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) ≤
      exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))) := by
  calc
    _ ≤ exp t * (exp t * ((1 + exp t * exp t) * (exp t * exp (-e)))) := by
      gcongr
    _ = exp (t + (t + (log (1 + exp (2*t)) + (t + -e)))) := by
      rw [exp_add, exp_add t, exp_add (log _), exp_log (by positivity), exp_add t, two_mul, exp_add]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [rate])

theorem orbit_rate (m : ℕ) (hm : 32 ≤ m) :
    6*(m:ℝ)+3+((m^4:ℕ):ℝ) + 3*(m:ℝ)^4 + log (1 + exp (2*(m:ℝ)^4)) ≤
      ((m^5:ℕ):ℝ) * log 2 := by
  have h : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m:ℝ) ≤ (m:ℝ)^4 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (m:ℝ)) (by decide : 1 ≤ (4:ℕ))
  have hlog : log (1 + exp (2*(m:ℝ)^4)) ≤ 1 + 2*(m:ℝ)^4 := by
    rw [log_le_iff_le_exp (by positivity), exp_add]
    have he := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*(m:ℝ)^4)
    nlinarith only [he, mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9] :
      2 ≤ exp 1) (exp_pos (2*(m:ℝ)^4)).le]
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hl
    linarith
  push_cast
  nlinarith only [hlog, hpow, h, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^4),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ)^5)]

theorem orbit_cost_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ (G : A) (U : B) (R : C) (P : D) (L : E) (x v : F),
      ‖G‖ ≤ exp ((m:ℝ)^4) → ‖U‖ ≤ exp ((m:ℝ)^4) → ‖R‖ ≤ exp ((m:ℝ)^4) →
      ‖P‖ ≤ exp ((m:ℝ)^4) → ‖L‖ ≤ exp ((m:ℝ)^4) → ‖x-v‖ ≤ ((2:ℝ)^(m^5))⁻¹ →
      ‖G‖ * (‖U‖ * ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) ≤
        exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))) := by
  filter_upwards [eventually_ge_atTop 32] with m hm
  intro G U R P L x v hg hu hr hp hl hx
  apply orbit_cost m _ _ (orbit_rate m hm) G U R P L x v hg hu hr hp hl
  rw [exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  exact hx

end Q484.JointCrystal
