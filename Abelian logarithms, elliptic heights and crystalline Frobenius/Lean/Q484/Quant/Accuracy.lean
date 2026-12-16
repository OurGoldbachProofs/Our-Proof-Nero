import Mathlib

open Filter Asymptotics

namespace Q484.Quant

private theorem large_power {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {e E : ℝ} (he : 0 < e) (hE : e < E) (C B : ℝ) :
    ∀ᶠ n in atTop, B + C * x n ^ e ≤ x n ^ E * Real.log 2 := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hE)).comp hx
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hx.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((|B| + C) / Real.log 2))] with n h hn
  change (|B| + C) / Real.log 2 ≤ x n ^ (E - e) at hn
  have hp : 0 < x n := by linarith
  have hr : 1 ≤ x n ^ e := Real.one_le_rpow h he.le
  have ha := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp hn) (by linarith : 0 ≤ x n ^ e)
  rw [← mul_assoc, ← Real.rpow_add hp, show e + (E - e) = E by ring] at ha
  nlinarith [le_abs_self B, mul_le_mul_of_nonneg_left hr (abs_nonneg B)]

/-- The argument uses natural logarithms. F is the absolute value at the
receiving place and A bounds the inverse absolute value of the denominator.
The hypothesis on A allows any fixed polynomial in H. -/
theorem quotient_accuracy {H P F A : ℕ → ℝ} {e E : ℝ}
    (hH : Tendsto H atTop atTop) (he : 0 < e) (hE : e < E)
    (hP : ∀ᶠ n in atTop, 0 < P n)
    (hg : (fun n => Real.log (P n)) =O[atTop] (fun n => Real.log (H n) ^ e))
    (B : ℝ) (hB : 0 < B)
    (hA : ∀ᶠ n in atTop, 0 < A n ∧ Real.log (A n) ≤ B * Real.log (H n))
    (hF : ∀ᶠ n in atTop, 0 < F n ∧
      (2 : ℝ) ^ (Real.log (H n) ^ E) < -Real.log (F n)) :
    ∀ᶠ n in atTop, F n * A n ≤ (2 : ℝ) ^ (-40 * P n) := by
  obtain ⟨C, hc⟩ := hg.exists_pos
  have hx : Tendsto (fun n => Real.log (H n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hH
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hA, hF, hP, hc.2, hx.eventually (eventually_ge_atTop 1),
    large_power hx he hE C (Real.log (80 * Real.log 2)),
    large_power hx he hE 1 (Real.log (2 * B)),
    hx.eventually ((isLittleO_log_rpow_atTop he).bound one_pos)]
    with n ha hf hp hc' hx' h1 h2 h3
  have hu : 0 < Real.log (H n) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.le e)] at hc' h3
  have h4 : 80 * Real.log 2 * P n ≤ (2 : ℝ) ^ (Real.log (H n) ^ E) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hp.ne', Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    linarith [le_abs_self (Real.log (P n))]
  have h5 : 2 * B * Real.log (H n) ≤ (2 : ℝ) ^ (Real.log (H n) ^ E) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hu.ne', Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    linarith [le_abs_self (Real.log (Real.log (H n)))]
  apply (Real.log_le_log_iff (mul_pos hf.1 ha.1) (by positivity)).mp
  rw [Real.log_mul hf.1.ne' ha.1.ne', Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  linarith [hf.2, ha.2]

/-- m ≤ 2M. A loss bounded by m^k may include the correction inside W. -/
theorem correction_accuracy {m M : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hM : ∀ᶠ n in atTop, m n ≤ 2 * M n) (k : ℕ) :
    ∀ᶠ n in atTop, m n ^ k * (2 : ℝ) ^ (-(M n ^ 5)) ≤
      (2 : ℝ) ^ (-(m n ^ 4)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hM, hm.eventually (eventually_ge_atTop 64),
    hm.eventually (eventually_ge_atTop ((k : ℝ) / Real.log 2))] with n h h64 hk
  have hp : 0 < m n := by linarith
  have ha := pow_le_pow_left₀ hp.le h 5
  have hb := mul_le_mul_of_nonneg_right h64 (pow_nonneg hp.le 4)
  have hd : m n ^ 2 ≤ m n ^ 4 := pow_le_pow_right₀ (by linarith : 1 ≤ m n) (by decide)
  have hc : m n ^ 2 + m n ^ 4 ≤ M n ^ 5 := by nlinarith
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp hk) hp.le
  have hf := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (Nat.cast_nonneg (α := ℝ) k)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (by norm_num : (0:ℝ) < 2), Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right hc hl.le, Nat.cast_nonneg (α := ℝ) k]

end Q484.Quant


