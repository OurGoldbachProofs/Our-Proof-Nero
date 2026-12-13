import Mathlib
open MeasureTheory Real Set Filter
open scoped Topology
namespace Leb

theorem reg_log (θ : ℝ) (hθ : 0 < θ) (hp : θ < π)
    (hr : IntervalIntegrable (fun t => sin t / |cos t - cos θ| - 1 / |t-θ|) volume 0 π) :
    (∫ t in (0:ℝ)..π, sin t / |cos t - cos θ| - 1 / |t-θ|) = -log (θ*(π-θ)) := by
  let G : ℝ → ℝ := fun t => log (dslope cos θ t)
  have hs := (sin_pos_of_pos_of_lt_pi hθ hp).ne'
  have nc : ∀ t ∈ Icc (0:ℝ) π, t ≠ θ → cos t - cos θ ≠ 0 := by
    intro t ht ne
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne ne with h|h
    · exact (cos_lt_cos_of_nonneg_of_le_pi ht.1 hp.le h).ne'
    · exact (cos_lt_cos_of_nonneg_of_le_pi hθ.le ht.2 h).ne
  have cont : ContinuousOn G (Icc 0 π) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.log
    · by_cases he : t = θ
      · subst t
        exact continuousAt_dslope_same.mpr (hasDerivAt_cos θ).differentiableAt
      exact (continuousAt_dslope_of_ne he).mpr continuous_cos.continuousAt
    · by_cases he : t = θ
      · rw [he, dslope_same, Real.deriv_cos]
        exact neg_ne_zero.mpr hs
      rw [dslope_of_ne cos he, slope_def_field]
      exact div_ne_zero (nc t ht he) (sub_ne_zero.mpr he)
  have der : ∀ t ∈ Icc (0:ℝ) π, t ≠ θ →
      HasDerivAt G (-sin t / (cos t - cos θ) - 1 / (t-θ)) t := by
    intro t ht ne
    have dc := (hasDerivAt_cos t).sub_const (cos θ)
    have dt := (hasDerivAt_id' t).sub_const θ
    apply ((dc.log (nc t ht ne)).sub (dt.log (sub_ne_zero.mpr ne))).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ne, dc.continuousAt.eventually_ne (nc t ht ne)] with x hx hn
    exact (congrArg log ((dslope_of_ne cos hx).trans (slope_def_field cos θ x))).trans
      (Real.log_div hn (sub_ne_zero.mpr hx))
  have l := hr.mono_set (show uIcc (0:ℝ) θ ⊆ uIcc 0 π by
    rw [uIcc_of_le hθ.le,uIcc_of_le pi_pos.le]; exact Icc_subset_Icc le_rfl hp.le)
  have r := hr.mono_set (show uIcc θ π ⊆ uIcc 0 π by
    rw [uIcc_of_le hp.le,uIcc_of_le pi_pos.le]; exact Icc_subset_Icc hθ.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals l r,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.le
      (f := fun t => -G t) (cont.neg.mono (Icc_subset_Icc le_rfl hp.le)) _ l,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le
      (cont.mono (Icc_subset_Icc hθ.le le_rfl)) _ r]
  · have a := nc 0 ⟨le_rfl,pi_pos.le⟩ hθ.ne
    have b := nc π ⟨pi_pos.le,le_rfl⟩ hp.ne'
    have prod : (cos 0 - cos θ) * (cos π - cos θ) = -(sin θ * sin θ) := by
      rw [cos_zero,cos_pi]
      nlinarith [sin_sq_add_cos_sq θ]
    unfold G
    rw [dslope_same, Real.deriv_cos, Real.log_neg_eq_log,
      dslope_of_ne cos hθ.ne, dslope_of_ne cos hp.ne', slope_def_field, slope_def_field,
      Real.log_div a (sub_ne_zero.mpr hθ.ne), Real.log_div b (sub_ne_zero.mpr hp.ne'),
      zero_sub, Real.log_neg_eq_log, Real.log_mul hθ.ne' (sub_ne_zero.mpr hp.ne')]
    have h := Real.log_mul a b
    rw [prod,Real.log_neg_eq_log,Real.log_mul hs hs] at h
    linarith
  · intro t ht
    have h := ht.1
    have ct := cos_lt_cos_of_nonneg_of_le_pi hθ.le (show t ≤ π by linarith [ht.2]) h
    rw [abs_of_neg (sub_neg.mpr ct),abs_of_pos (sub_pos.mpr h)]
    convert der t ⟨by linarith,by linarith [ht.2]⟩ h.ne' using 1
    rw [div_neg]
    ring
  · intro t ht
    have h := ht.2
    have ct := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ t by linarith [ht.1]) hp.le h
    rw [abs_of_pos (sub_pos.mpr ct),abs_of_neg (sub_neg.mpr h)]
    convert (der t ⟨by linarith [ht.1],by linarith⟩ h.ne).neg using 1
    rw [div_neg]
    ring
#print axioms reg_log
end Leb
