import Mathlib
open Real Set Filter
namespace Leb
noncomputable section
private def signedSlope (θ t : ℝ) :=
  (1 - cos t * cos θ) / (cos t - cos θ)^2 - 1 / (t-θ)^2

private theorem slope_nonneg {θ t : ℝ} (ht : t ≠ θ) (hc : cos t ≠ cos θ) :
    0 ≤ signedSlope θ t := by
  have a := Real.cos_two_mul_eq_one_sub ((t+θ)/2)
  rw [show 2*((t+θ)/2) = t+θ by ring] at a
  have b : sin ((t+θ)/2)^2 ≤ 1 - cos t * cos θ := by
    linarith [two_mul_cos_mul_cos t θ, cos_le_one (t-θ)]
  unfold signedSlope
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)), one_mul]
  calc
    _ = 4 * sin ((t+θ)/2)^2 * sin ((t-θ)/2)^2 := by rw [cos_sub_cos]; ring
    _ ≤ 4 * sin ((t+θ)/2)^2 * ((t-θ)/2)^2 :=
      mul_le_mul_of_nonneg_left sin_sq_le_sq (by positivity)
    _ = sin ((t+θ)/2)^2 * (t-θ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (sq_nonneg _)

private theorem slope_deriv {θ t : ℝ} (ht : t ≠ θ) (hc : cos t ≠ cos θ) :
    HasDerivAt (fun x => sin x / (cos x-cos θ) + 1 / (x-θ)) (signedSlope θ t) t := by
  have a := (hasDerivAt_sin t).fun_div ((hasDerivAt_cos t).sub_const (cos θ)) (sub_ne_zero.mpr hc)
  have b := (hasDerivAt_const t (1:ℝ)).fun_div ((hasDerivAt_id' t).sub_const θ) (sub_ne_zero.mpr ht)
  convert a.add b using 1
  unfold signedSlope
  rw [show cos t * (cos t - cos θ) - sin t * -sin t = 1 - cos t * cos θ by
    linarith [sin_sq_add_cos_sq t]]
  ring

private theorem slope_cont {θ t : ℝ} (ht : t ≠ θ) (hc : cos t ≠ cos θ) :
    ContinuousAt (signedSlope θ) t := by
  unfold signedSlope
  have h := sub_ne_zero.mpr ht
  have k := sub_ne_zero.mpr hc
  fun_prop (disch := positivity)

section
variable (θ : ℝ) (hθ : 0 < θ) (hp : θ < π)
include hθ hp
private theorem cos_left {t : ℝ} (ht : t ∈ (Ioo 0 θ)) : cos θ < cos t :=
  strictAntiOn_cos ⟨ht.1.le, (ht.2.trans hp).le⟩ ⟨hθ.le,hp.le⟩ ht.2

private theorem slope_left {t : ℝ} (ht : t ∈ (Ioo 0 θ)) :
    HasDerivAt (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (signedSlope θ t) t := by
  have hc := cos_left θ hθ hp ht
  apply (slope_deriv ht.2.ne hc.ne').congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  have h := cos_left θ hθ hp hx
  simp only [abs_of_pos (sub_pos.mpr h),abs_of_neg (sub_neg.mpr hx.2),div_neg, sub_neg_eq_add]

theorem reg_diff_left : DifferentiableOn ℝ (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (Ioo 0 θ) :=
  fun _ ht => (slope_left θ hθ hp ht).differentiableAt.differentiableWithinAt

theorem reg_cont_left : ContinuousOn (deriv (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|)) (Ioo 0 θ) := by
  have h : ContinuousOn (signedSlope θ) (Ioo 0 θ) := by
    intro t ht
    have hc := cos_left θ hθ hp ht
    exact (slope_cont ht.2.ne hc.ne').continuousWithinAt
  exact h.congr fun _ ht => (slope_left θ hθ hp ht).deriv

theorem reg_mono : MonotoneOn (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (Ioo 0 θ) := by
  have hd := reg_diff_left θ hθ hp
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hd.continuousOn (hd.mono interior_subset)
  intro t hi
  have ht : t ∈ (Ioo 0 θ) := interior_subset hi
  rw [(slope_left θ hθ hp ht).deriv]
  have hc := cos_left θ hθ hp ht
  exact slope_nonneg ht.2.ne hc.ne'
end

section
variable (θ : ℝ) (hθ : 0 < θ) (hp : θ < π)
include hθ hp
private theorem cos_right {t : ℝ} (ht : t ∈ (Ioo θ π)) : cos t < cos θ :=
  strictAntiOn_cos ⟨hθ.le,hp.le⟩ ⟨(hθ.trans ht.1).le,ht.2.le⟩ ht.1

private theorem slope_right {t : ℝ} (ht : t ∈ (Ioo θ π)) :
    HasDerivAt (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (-signedSlope θ t) t := by
  have hc := cos_right θ hθ hp ht
  apply (slope_deriv ht.1.ne' hc.ne).neg.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  have h := cos_right θ hθ hp hx
  simp only [Pi.neg_apply,abs_of_neg (sub_neg.mpr h),abs_of_pos (sub_pos.mpr hx.1),div_neg]; ring

theorem reg_diff_right : DifferentiableOn ℝ (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (Ioo θ π) :=
  fun _ ht => (slope_right θ hθ hp ht).differentiableAt.differentiableWithinAt

theorem reg_cont_right : ContinuousOn (deriv (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|)) (Ioo θ π) := by
  have h : ContinuousOn (signedSlope θ) (Ioo θ π) := by
    intro t ht
    have hc := cos_right θ hθ hp ht
    exact (slope_cont ht.1.ne' hc.ne).continuousWithinAt
  exact h.neg.congr fun _ ht => (slope_right θ hθ hp ht).deriv

theorem reg_anti : AntitoneOn (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) (Ioo θ π) := by
  have hd := reg_diff_right θ hθ hp
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hd.continuousOn (hd.mono interior_subset)
  intro t hi
  have ht : t ∈ (Ioo θ π) := interior_subset hi
  rw [(slope_right θ hθ hp ht).deriv]
  have hc := cos_right θ hθ hp ht
  exact neg_nonpos.mpr <| slope_nonneg ht.1.ne' hc.ne
end
#print axioms reg_mono
#print axioms reg_anti
end
end Leb
