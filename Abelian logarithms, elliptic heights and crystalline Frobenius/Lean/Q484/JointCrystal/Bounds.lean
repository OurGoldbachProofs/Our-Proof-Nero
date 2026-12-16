import Q484.Crystal.Budget

namespace Q484.Crystal
open Real

theorem frame_bounds_of_exp {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z : I → E) (a : I) (D : I → ℝ) (t e : ℝ)
    (ht : 0 ≤ t) (he : 2*t+1 ≤ e)
    (hp : ‖φ‖ ≤ exp t) (hz : ‖Z a‖ ≤ exp t)
    (hd : ∀ i, ‖d i‖ ≤ exp t) (hf : ∀ i, ‖f i‖ ≤ exp t)
    (ha : exp (-t) ≤ ‖φ (Z a)‖) (hb : exp (-t) ≤ ‖f a‖)
    (h0 : ∀ i, 0 ≤ D i) (hD : ∀ i, D i ≤ exp (-e)) :
    ‖φ‖ * D a < ‖φ (Z a)‖ / 2 ∧
    ∀ i, (1 + ‖φ‖ / (‖φ (Z a)‖ / 2) * (‖Z a‖ + D a)) *
      (‖d i‖ * (D i + ‖f i / f a‖ * D a)) ≤ exp (6*t+3-e) := by
  have h1 : 2 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : 10 ≤ exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    have h : (2.5 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (10 : ℝ) ≤ 2.5 * 2.5 * 2.5)
      (mul_le_mul (mul_le_mul h h (by norm_num) (exp_pos _).le) h (by norm_num) (by positivity))
  have hDa := h0 a
  have hpa := (exp_pos _).trans_le ha
  have hfa := (exp_pos _).trans_le hb
  constructor
  · apply lt_of_le_of_lt (mul_le_mul hp (hD a) hDa (exp_pos _).le)
    rw [← exp_add, lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (mul_lt_mul_of_pos_left h1 (exp_pos _)).trans_le (by
      rw [← exp_add]
      exact (exp_le_exp.mpr (by linarith : t + -e + 1 ≤ -t)).trans ha)
  intro i
  have hi := h0 i
  have hratio : ‖f i / f a‖ ≤ exp (2*t) := by
    rw [norm_div, div_le_iff₀ hfa]
    apply le_trans (hf i)
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (exp_pos (2*t)).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hphi : ‖φ‖ / (‖φ (Z a)‖ / 2) ≤ 2 * exp (2*t) := by
    rw [div_le_iff₀ (by positivity : 0 < ‖φ (Z a)‖ / 2)]
    apply le_trans hp
    calc
      _ = exp (2*t) * exp (-t) := by rw [← exp_add]; congr 1 <;> ring
      _ ≤ exp (2*t) * ‖φ (Z a)‖ := mul_le_mul_of_nonneg_left ha (exp_pos _).le
      _ = _ := by ring
  have hsum : ‖Z a‖ + D a ≤ 2 * exp t := by
    rw [two_mul]
    exact add_le_add hz ((hD a).trans (exp_le_exp.mpr (by linarith)))
  have hleft : 1 + ‖φ‖ / (‖φ (Z a)‖ / 2) * (‖Z a‖ + D a) ≤ 5 * exp (3*t) := by
    have h := mul_le_mul hphi hsum (by positivity) (by positivity)
    rw [mul_mul_mul_comm, ← exp_add, show 2*t+t = 3*t by ring] at h
    linarith only [h, Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 3*t)]
  have hright : D i + ‖f i / f a‖ * D a ≤ 2 * exp (2*t + -e) := by
    rw [two_mul]
    refine add_le_add ((hD i).trans (exp_le_exp.mpr (by linarith))) ?_
    rw [exp_add]
    exact mul_le_mul hratio (hD a) hDa (exp_pos _).le
  calc
    _ ≤ 5 * exp (3*t) * (exp t * (2 * exp (2*t + -e))) :=
      mul_le_mul hleft (mul_le_mul (hd i) hright (by positivity) (exp_pos _).le)
        (by positivity) (by positivity)
    _ = 10 * exp (3*t + (t + (2*t + -e))) := by simp only [exp_add]; ring
    _ ≤ exp 3 * exp (3*t + (t + (2*t + -e))) :=
      mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1 <;> ring

theorem frame_exp_precision (t e : ℝ) (m : ℕ)
    (rate : 6*t + 3 + (m^4 : ℕ) ≤ e) :
    exp (6*t+3-e) ≤ ((2 : ℝ)^(m^4))⁻¹ := by
  apply le_trans (b := exp (-((m^4 : ℕ) : ℝ))) (exp_le_exp.mpr (by linarith))
  rw [exp_neg, ← mul_one (((m^4 : ℕ) : ℝ)), exp_nat_mul]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2^(m^4))
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ exp 1) _)

end Q484.Crystal
