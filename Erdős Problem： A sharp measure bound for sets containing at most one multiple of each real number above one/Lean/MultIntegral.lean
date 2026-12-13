import MultDefs
open Set MeasureTheory
open scoped ENNReal
namespace Multiples

private theorem c_eq (a b : ℝ) :
    cutoff a b = (Ioc a b).indicator (fun _ => (1 : ℝ)) := by
  ext x
  simp [cutoff, Set.indicator, mem_Ioc]

private theorem c_pos (a b x : ℝ) : 0 ≤ cutoff a b x := by
  unfold cutoff
  split <;> norm_num

private theorem c_meas (a b : ℝ) : Measurable (cutoff a b) := by
  rw [c_eq]
  exact measurable_const.indicator measurableSet_Ioc

private theorem c_int (a b : ℝ) : Integrable (cutoff a b) := by
  rw [c_eq]
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const measure_Ioc_lt_top.ne

private theorem c_val (a b : ℝ) : (∫ x, cutoff a b x) = max (b-a) 0 := by
  rw [c_eq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]

theorem weight_nonneg (T x : ℝ) : 0 ≤ weight T x := by
  unfold weight
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (c_pos _ _ _)
    (mul_nonneg (by norm_num) (c_pos _ _ _))) (mul_nonneg (by norm_num) (c_pos _ _ _)))
    (mul_nonneg (by norm_num) (c_pos _ _ _))) (mul_nonneg (by norm_num) (c_pos _ _ _))

theorem weight_zero (T : ℝ) {x : ℝ} (h : x ≤ 1) : weight T x = 0 := by
  simp [weight, cutoff, not_lt.mpr h, show ¬ (9:ℝ)/4 < x by linarith,
    show ¬ (20:ℝ)/3/5 < x by linarith]

theorem weight_measurable (T : ℝ) : Measurable (weight T) :=
  ((((c_meas _ _).add (measurable_const.mul (c_meas _ _))).add
    (measurable_const.mul (c_meas _ _))).add
    (measurable_const.mul (c_meas _ _))).add (measurable_const.mul (c_meas _ _))

theorem smallWeight_nonneg (x : ℝ) : 0 ≤ smallWeight x :=
  add_nonneg (c_pos _ _ _) (c_pos _ _ _)

theorem smallWeight_zero {x : ℝ} (h : x ≤ 1) : smallWeight x = 0 := by
  simp [smallWeight, cutoff, not_lt.mpr h]

theorem smallWeight_measurable : Measurable smallWeight :=
  (c_meas _ _).add (c_meas _ _)

theorem smallWeight_integral :
    (∫⁻ x, ENNReal.ofReal (smallWeight x)) = ENNReal.ofReal (3/2) := by
  have hi : Integrable smallWeight := (c_int 1 2).add (c_int 1 (3/2))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall smallWeight_nonneg)]
  unfold smallWeight
  rw [integral_add (c_int _ _) (c_int _ _), c_val, c_val]
  norm_num

set_option maxHeartbeats 1400000 in
theorem weight_integral (T : ℝ) :
    (∫⁻ x, ENNReal.ofReal (weight T x)) =
      ENNReal.ofReal (19/12 + max (min T (27/4) - 20/3) 0 / 60) := by
  have h₁ := c_int 1 2
  have h₂ := (c_int 1 (5/3)).const_mul (17/40 : ℝ)
  have h₃ := (c_int 1 (3/2)).const_mul (23/40 : ℝ)
  have h₄ := (c_int (9/4) (5/2)).const_mul (1/20 : ℝ)
  have h₅ := (c_int (20/3/5) (min T (27/4)/5)).const_mul (1/12 : ℝ)
  have hi : Integrable (weight T) := (((h₁.add h₂).add h₃).add h₄).add h₅
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (weight_nonneg T))]
  unfold weight
  have h₁₂ : Integrable (fun x => cutoff 1 2 x + 17/40 * cutoff 1 (5/3) x) := h₁.add h₂
  have h₁₂₃ : Integrable (fun x => cutoff 1 2 x + 17/40 * cutoff 1 (5/3) x + 23/40 * cutoff 1 (3/2) x) := h₁₂.add h₃
  have h₁₂₃₄ : Integrable (fun x => cutoff 1 2 x + 17/40 * cutoff 1 (5/3) x + 23/40 * cutoff 1 (3/2) x + 1/20 * cutoff (9/4) (5/2) x) := h₁₂₃.add h₄
  rw [integral_add h₁₂₃₄ h₅, integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]
  simp only [integral_const_mul, c_val]
  congr 1
  generalize min T (27 / 4) = t
  norm_num
  simp only [max_def]
  split_ifs <;> linarith
#print axioms weight_integral
#print axioms smallWeight_integral
end Multiples
