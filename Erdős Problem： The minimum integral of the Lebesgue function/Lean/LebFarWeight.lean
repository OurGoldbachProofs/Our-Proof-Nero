import LebBase
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb.Weight

theorem averaging (t s : ℝ) :
    2*w t - s^2 ≤ w (t-s) + w (t+s) := by
  unfold w
  have add := abs_add_le (sin (t-s)) (sin (t+s))
  rw [sin_sub, sin_add, show sin t*cos s-cos t*sin s+(sin t*cos s+cos t*sin s)
    = 2 * sin t * cos s by ring, abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at add
  have cmp := mul_le_mul_of_nonneg_left
    ((Real.one_sub_sq_div_two_le_cos (x:=s)).trans (le_abs_self _)) (abs_nonneg (sin t))
  rw [sin_sub,sin_add]
  nlinarith [mul_le_mul_of_nonneg_right (abs_sin_le_one t) (sq_nonneg s),
    Real.sin_sub t s, Real.sin_add t s]

theorem smooth_cont {ρ : ℝ} (hc : Continuous (poisson ρ)) :
    Continuous (smooth ρ w) := by
  unfold smooth w
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem smooth_mass {ρ : ℝ} (hc : Continuous (poisson ρ))
    (norm : ∀ t, (∫ s in -π..π, poisson ρ (t-s)) = 2*π) :
    (∫ t in -π..π, smooth ρ w t) = ∫ t in -π..π, w t := by
  unfold smooth
  rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap]
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [intervalIntegral.integral_mul_const]
    have e : (∫ t in -π..π, poisson ρ (t-s)) = 2*π := by
      convert norm s using 1
      apply intervalIntegral.integral_congr
      intro t _
      simp [poisson,Real.cos_sub, mul_comm]
    rw [e]
    field_simp
  · apply IntegrableOn.mono_set _ (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    apply ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    apply Continuous.continuousOn
    unfold Function.uncurry w
    fun_prop
set_option maxHeartbeats 1800000 in
theorem center (ρ t : ℝ) :
    smooth ρ w t = 1/(2*π) * ∫ s in -π..π, poisson ρ s * w (t-s) := by
  let f := fun s => poisson ρ s * w (t-s)
  have per : Function.Periodic f (2*π) := by
    intro s
    simp [f,w,poisson,show t-(s+2*π) = t-s-2*π by ring, Real.sin_sub_two_pi]
  unfold smooth
  apply congrArg (fun y : ℝ => 1/(2*π)*y)
  have id : (fun s => poisson ρ (t-s)*w s) = fun s => f (t-s) := by
    ext s; simp [f]
  rw [id, intervalIntegral.integral_comp_sub_left]
  have e := per.intervalIntegral_add_eq (t-π) (-π)
  rw [show t-π+2*π=t - -π by ring, show -π+2*π = π by ring] at e
  exact e

theorem uniform {ρ : ℝ} (hc : Continuous (poisson ρ)) (pos : ∀ s, 0 ≤ poisson ρ s)
    (norm : (∫ s in -π..π, poisson ρ s) = 2*π) (t : ℝ) :
    |smooth ρ w t - w t| ≤ 1/(2*π) * ∫ s in -π..π, poisson ρ s * |s| := by
  have eq : smooth ρ w t - w t = 1/(2*π) * ∫ s in -π..π, poisson ρ s * (w (t-s) - w t) := by
    simp_rw [mul_sub]
    rw [center, intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, norm]
    · field_simp
    all_goals apply Continuous.intervalIntegrable; unfold w; fun_prop
  rw [eq, abs_mul,abs_of_pos (show 0 < 1/(2*π) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : -π ≤ π := by linarith [pi_pos]
  refine (intervalIntegral.abs_integral_le_integral_abs hp).trans ?_
  apply intervalIntegral.integral_mono_on hp
  · apply Continuous.intervalIntegrable; unfold w; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro s _
  rw [abs_mul, abs_of_nonneg (pos s)]
  apply mul_le_mul_of_nonneg_left _ (pos s)
  exact (abs_abs_sub_abs_le _ _).trans (by simpa using Real.abs_sin_sub_sin_le (t-s) t)
theorem lower {ρ : ℝ} (hc : Continuous (poisson ρ)) (pos : ∀ s, 0 ≤ poisson ρ s)
    (norm : (∫ s in -π..π, poisson ρ s) = 2*π) (t : ℝ) :
    2 * π * (2*w t - 2*smooth ρ w t) ≤ ∫ s in -π..π, poisson ρ s * s^2 := by
  have sym : (∫ s in -π..π, poisson ρ s * w (t+s)) =
      ∫ s in -π..π, poisson ρ s * w (t-s) := by
    simpa [poisson, sub_eq_add_neg] using
      (intervalIntegral.integral_comp_neg (fun s => poisson ρ s * w (t-s)) (a := -π) (b := π))
  have hp : -π ≤ π := by linarith [pi_pos]
  have le : (∫ s in -π..π, poisson ρ s * (2*w t) - poisson ρ s * w (t-s) -
      poisson ρ s * w (t+s)) ≤ ∫ s in -π..π, poisson ρ s * s^2 := by
    apply intervalIntegral.integral_mono_on hp
    · apply Continuous.intervalIntegrable; unfold w; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    intro s _
    linarith [mul_le_mul_of_nonneg_left (averaging t s) (pos s)]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,
      intervalIntegral.integral_mul_const,norm,sym] at le
  · rw [center]
    apply le_trans _ le
    field_simp
    linarith
  all_goals apply Continuous.intervalIntegrable; unfold w; fun_prop
theorem total {ρ : ℝ} (hc : Continuous (poisson ρ)) (pos : ∀ s, 0 ≤ poisson ρ s)
    (norm : ∀ t, (∫ s in -π..π, poisson ρ (t-s)) = 2*π)
    (mass : (∫ s in -π..π, poisson ρ s) = 2*π) :
    (∫ t in -π..π, |smooth ρ w t - w t|) ≤ ∫ s in -π..π, poisson ρ s * s^2 := by
  have hp : -π ≤ π := by linarith [pi_pos]
  let m := ∫ s in -π..π, poisson ρ s * s^2
  have mp : 0 ≤ m := intervalIntegral.integral_nonneg hp (fun s _ => mul_nonneg (pos s) (sq_nonneg _))
  have hw : Continuous w := by unfold w; fun_prop
  have cs := smooth_cont hc
  calc
    _ ≤ ∫ t in -π..π, smooth ρ w t - w t + m/(2*π) := by
      apply intervalIntegral.integral_mono_on hp
      · exact (cs.sub hw).abs.intervalIntegrable _ _
      · exact ((cs.sub hw).add continuous_const).intervalIntegrable _ _
      intro t _
      have h := (le_div_iff₀' (by positivity : 0 < 2*π)).mpr (lower hc pos mass t)
      change 2*w t - 2*smooth ρ w t ≤ m/(2*π) at h
      exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ m/(2*π) by positivity]⟩
    _ = m := by
      have hd : Continuous (fun t => smooth ρ w t - w t) := cs.sub hw
      rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_sub (cs.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
        smooth_mass hc norm, intervalIntegral.integral_const,smul_eq_mul]
      field_simp
      ring
theorem estimate {n : ℕ} (hn : 1 ≤ log n) (hp : 0 < h n)
    (hc : Continuous (poisson (r n))) (pos : ∀ s, 0 ≤ poisson (r n) s)
    (norm : ∀ t, (∫ s in -π..π, poisson (r n) (t-s)) = 2*π)
    (first : (∫ s in -π..π, poisson (r n) s * |s|) ≤ 200*h n*log (4/h n))
    (second : (∫ s in -π..π, poisson (r n) s * s^2) ≤ 200*h n) :
    (∀ t, |smooth (r n) w t - w t| ≤ 200*h n*log n) ∧
    (∫ t in -π..π, |smooth (r n) w t - w t|) ≤ 200*h n := by
  have mass : (∫ s in -π..π, poisson (r n) s) = 2*π := by
    simpa [poisson] using norm 0
  refine ⟨fun t => (uniform hc pos mass t).trans ?_, (total hc pos norm mass).trans second⟩
  have pn : (0:ℝ) < n := by
    by_contra! h
    rw [show (n:ℝ) = 0 by linarith [Nat.cast_nonneg (α:=ℝ) n],log_zero] at hn
    linarith
  have hlog : log (4/h n) ≤ log n := by
    apply log_le_log (by positivity)
    rw [div_le_iff₀ hp]
    unfold h
    field_simp
    linarith
  have l : 0 ≤ log n := by linarith
  exact (mul_le_mul_of_nonneg_left (first.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      (by positivity)).trans (mul_le_of_le_one_left (by positivity)
        ((div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [pi_gt_three])))
end Leb.Weight
