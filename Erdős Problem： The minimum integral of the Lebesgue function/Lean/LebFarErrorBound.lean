import LebFarError

open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb

private theorem shifted_err {a b c k d : ℝ} (hk : |k| ≤ 1) (ha : |a-k*b| ≤ d) :
    |a-k*c| ≤ d + |b-c| := by
  rw [show a-k*c = (a-k*b)+k*(b-c) by ring]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hk

theorem discrepancy_from {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (grid : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |smoothA (zeros n) t - 2/π * smooth (r n) w t| ≤ C / n ∧
      |smoothB (zeros n) t - 1/π * smooth (r n) w t| ≤ C / n)
    (weight : ∀ᶠ n : ℕ in atTop,
      (∀ t : ℝ, |smooth (r n) w t - w t| ≤ D * h n * Real.log n) ∧
      (∫ t in (-π)..π, |smooth (r n) w t - w t|) ≤ D * h n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, Continuous (discrepancy n) ∧
      (∀ t, discrepancy n t ≤ A * h n * Real.log n) ∧
      (∫ t in (-π)..π, discrepancy n t) ≤ A * h n := by
  have hp := Real.pi_gt_three
  refine ⟨2*D + 2*π*(2*C+2),by positivity,?_⟩
  filter_upwards [grid,weight,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop 1] with n gn wn hn n1
  change (1 : ℝ) ≤ Real.log n at hn
  have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
  have np : (0:ℝ) < n := by linarith
  have nh : 1/(n:ℝ) ≤ h n := by
    unfold h
    exact div_le_div_of_nonneg_right (by linarith) np.le
  have nh8 : 1/(n:ℝ)^8 ≤ h n := by
    apply le_trans _ nh
    exact one_div_le_one_div_of_le np (le_self_pow₀ n1' (by decide))
  have hnpos : 0 < h n := lt_of_lt_of_le (by positivity) nh
  have ch : C / n ≤ C * h n := by
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left nh hc
  have bound (t : ℝ) :
      discrepancy n t ≤ 2 * |smooth (r n) w t - w t| + (2*C+2)*h n := by
    have h1 := shifted_err (by rw [abs_of_pos (by positivity : 0 < 2/π), div_le_iff₀ pi_pos]; linarith)
      (c := w t) (gn t).1
    have h2 := shifted_err (by rw [abs_of_pos (by positivity : 0 < 1/π), div_le_iff₀ pi_pos]; linarith)
      (c := w t) (gn t).2
    unfold discrepancy
    linarith
  have hr : 0 < r n := Real.exp_pos _
  have ht : r n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hnpos)
  have cp : Continuous (poisson (r n)) := by
    unfold poisson
    refine Continuous.div (f := fun _ : ℝ => 1 - r n ^ 2) (g := fun t : ℝ => 1-2*r n*Real.cos t+r n^2) continuous_const ?_ ?_
    · fun_prop
    intro t
    exact ne_of_gt (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr.le,sq_pos_of_pos (sub_pos.mpr ht)])
  have conv (f : ℝ → ℝ) (hf : Continuous f) : Continuous (smooth (r n) f) := by
    unfold smooth
    apply continuous_const.mul
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s : ℝ => poisson (r n) (t-s) * f s) (by fun_prop) _ _
  have ca : Continuous (smoothA (zeros n)) := conv _ (by unfold density p nodal; fun_prop)
  have cb : Continuous (smoothB (zeros n)) := by unfold smoothB; fun_prop
  have cw : Continuous w := Real.continuous_sin.abs
  have cs := conv _ cw
  have cd : Continuous (discrepancy n) := by unfold discrepancy; fun_prop
  refine ⟨cd,?_,?_⟩
  · intro t
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2*π*Real.log n by nlinarith)
      (show 0 ≤ (2*C+2)*h n by positivity)
    linarith only [hm, bound t, wn.1 t]
  · have ci : Continuous (fun t => 2 * |smooth (r n) w t - w t|) := by fun_prop
    have hle := intervalIntegral.integral_mono (μ := volume) (a := -π) (b := π) (by linarith)
      (cd.intervalIntegrable _ _) ((ci.add continuous_const).intervalIntegrable _ _) bound
    simp only [Pi.add_apply] at hle
    rw [intervalIntegral.integral_add (ci.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith only [hle,wn.2]

#print axioms discrepancy_from
end Leb
