import Mathlib

open MeasureTheory

namespace Q484.Smooth

/- Trigonometric estimates for the half-circle convolution in the paragraph
   preceding "Rounding in the original bases". -/
theorem cosine_tail (n : ℕ) {δ t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ |t|)
    (ht' : |t| ≤ 1 / 2) :
    Real.cos (Real.pi * t) ^ (2 * n) ≤ Real.exp (-(4 * δ ^ 2) * n) := by
  have ha : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
  have hs : 2 * δ ≤ |Real.sin (Real.pi * t)| := by
    calc
      _ ≤ 2 * |t| := by linarith
      _ = 2 / Real.pi * |Real.pi * t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
          div_mul_cancel₀ _ Real.pi_pos.ne']
      _ ≤ _ := Real.mul_abs_le_abs_sin ha
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq_abs] at hs2
  have hc : Real.cos (Real.pi * t) ^ 2 ≤ Real.exp (-(4 * δ ^ 2)) := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t), Real.add_one_le_exp (-(4 * δ ^ 2))]
  rw [pow_mul, mul_comm (-(4 * δ ^ 2)), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hc n

private theorem cosine_bernoulli (x : ℝ) (n : ℕ) :
    1 - n * Real.sin x ^ 2 ≤ Real.cos x ^ (2 * n) := by
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (Real.cos x ^ 2) n, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sq_nonneg (Real.cos x)))
    rw [show Real.cos x ^ 2 = 1 - Real.sin x ^ 2 by
      linarith [Real.sin_sq_add_cos_sq x]]
    linarith [show 0 ≤ (n : ℝ) * Real.sin x ^ 4 by positivity]

theorem cosine_integral_lower (n : ℕ) (hn : 1 ≤ n) :
    1 / (8 * Real.sqrt n) ≤
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (Real.pi * t) ^ (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt hn'
  have hspos : 0 < Real.sqrt n := by linarith
  let r := 1 / (8 * Real.sqrt n)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := by
    unfold r
    apply (div_le_iff₀ (by positivity : 0 < 8 * Real.sqrt n)).2
    linarith
  have hc : Continuous (fun t : ℝ => Real.cos (Real.pi * t) ^ (2 * n)) := by fun_prop
  calc
    _ = ∫ _t in -r..r, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      change r = _
      ring
    _ ≤ ∫ t in -r..r, Real.cos (Real.pi * t) ^ (2 * n) := by
      apply intervalIntegral.integral_mono_on (by linarith : -r ≤ r)
        intervalIntegrable_const (hc.intervalIntegrable _ _)
      intro t ht
      have ht' : |t| ≤ r := abs_le.mpr ht
      have hprod : |t| * (8 * Real.sqrt n) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 8 * Real.sqrt n)).mp ht'
      have hbound : Real.sqrt n * |Real.sin (Real.pi * t)| ≤ 1 / 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
          (Real.sqrt_nonneg (n : ℝ))) ?_
        rw [abs_mul, abs_of_pos Real.pi_pos]
        linarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le
          (show 0 ≤ Real.sqrt n * |t| by positivity)]
      have hsq := pow_le_pow_left₀ (by positivity) hbound 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs] at hsq
      exact le_trans (by linarith) (cosine_bernoulli (Real.pi * t) n)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        hr' _ (hc.intervalIntegrable _ _)
      exact Filter.Eventually.of_forall fun t => by
        change 0 ≤ Real.cos (Real.pi * t) ^ (2 * n)
        rw [pow_mul]
        positivity

end Q484.Smooth
