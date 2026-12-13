import LebInverseBase
open Real MeasureTheory
open scoped Real
noncomputable section
namespace Leb
variable {ρ : ℝ} (hr : 0 < ρ) (ht : ρ < 1)
include hr ht

private theorem poissonC_cont : Continuous (poisson ρ) := by
  unfold poisson
  have den : Continuous (fun t : ℝ => 1-2*ρ*Real.cos t+ρ^2) := by fun_prop
  refine (continuous_const (y := 1-ρ^2)).div den ?_
  intro t
  change 1-2*ρ*Real.cos t+ρ^2 ≠ 0
  exact ne_of_gt (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr.le, sq_pos_of_pos (sub_pos.mpr ht)])

theorem continuous_smoothC_param {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℂ} {x : X → ℝ} (hf : Continuous (Function.uncurry f)) (hx : Continuous x) :
    Continuous (fun a => smoothC ρ (f a) (x a)) := by
  unfold smoothC
  exact (continuous_const (y := (1/(2*π) : ℝ))).smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a s => poisson ρ (x a - s) • f a s)
    (((poissonC_cont hr ht).comp ((hx.comp continuous_fst).sub continuous_snd)).smul hf) _ _)

theorem continuous_smoothC {f : ℝ → ℂ} (hf : Continuous f) : Continuous (smoothC ρ f) :=
  continuous_smoothC_param hr ht (f := fun _ : ℝ => f) (hf.comp continuous_snd) continuous_id

theorem continuous_smoothC_right {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (fun x y => smoothC ρ (f x) y)) :=
  continuous_smoothC_param hr ht (f := fun p : ℝ × ℝ => f p.1)
    (hf.comp ((continuous_fst.fst).prodMk continuous_snd)) continuous_snd

theorem continuous_smoothC_left {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (fun x y => smoothC ρ (fun u => f u y) x)) :=
  continuous_smoothC_param hr ht (f := fun p : ℝ × ℝ => fun u => f u p.2)
    (hf.comp (continuous_snd.prodMk continuous_fst.snd)) continuous_fst

private theorem smoothC_integrable {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    IntervalIntegrable (fun s => poisson ρ (t-s) • f s) volume (-π) π :=
  (((poissonC_cont hr ht).comp (continuous_const.sub continuous_id)).smul hf).intervalIntegrable _ _

theorem smoothC_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    smoothC ρ (fun u => f u + g u) t = smoothC ρ f t + smoothC ρ g t := by
  unfold smoothC
  simp_rw [smul_add]
  rw [intervalIntegral.integral_add (smoothC_integrable hr ht hf t) (smoothC_integrable hr ht hg t),
      smul_add]

theorem smoothC_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    smoothC ρ (fun u => f u - g u) t = smoothC ρ f t - smoothC ρ g t := by
  unfold smoothC
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (smoothC_integrable hr ht hf t) (smoothC_integrable hr ht hg t),
      smul_sub]

theorem smoothC_re {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    (smoothC ρ f t).re = smooth ρ (fun u => (f u).re) t := by
  have h := smoothC_integrable hr ht hf t
  unfold smoothC smooth intervalIntegral
  simp only [Complex.smul_re, Complex.sub_re, smul_eq_mul]
  have a := integral_re h.1
  have b := integral_re h.2
  have re_eq : ∀ z : ℂ, RCLike.re z = z.re := fun _ => rfl
  simp only [re_eq] at a b
  rw [← a, ← b]
  simp only [Complex.smul_re, smul_eq_mul]

omit hr ht in
private theorem smoothC_flat (ρ x y : ℝ) (f : ℝ → ℝ → ℂ) :
    smoothC ρ (fun t => smoothC ρ (f t) y) x =
      (1 / (2*π) : ℝ) • (1 / (2*π) : ℝ) •
        ∫ t in (-π)..π, ∫ s in (-π)..π, poisson ρ (x-t) • poisson ρ (y-s) • f t s := by
  unfold smoothC
  simp_rw [intervalIntegral.integral_smul (poisson ρ (x-_)),
    smul_comm (poisson ρ (x-_)) (1 / (2*π) : ℝ)]
  rw [intervalIntegral.integral_smul]

theorem smoothC_swap {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (x y : ℝ) :
    smoothC ρ (fun t => smoothC ρ (f t) y) x =
    smoothC ρ (fun s => smoothC ρ (fun t => f t s) x) y := by
  rw [smoothC_flat, smoothC_flat ρ y x (fun s t => f t s)]
  have hh : Continuous (Function.uncurry (fun t s => poisson ρ (x-t) • poisson ρ (y-s) • f t s)) :=
    ((poissonC_cont hr ht).comp (continuous_const.sub continuous_fst)).smul
      (((poissonC_cont hr ht).comp (continuous_const.sub continuous_snd)).smul hf)
  rw [intervalIntegral_intervalIntegral_swap (F := fun t s => poisson ρ (x-t) • poisson ρ (y-s) • f t s)]
  · simp_rw [smul_comm (poisson ρ (x-_)) (poisson ρ (y-_))]
  · exact (hh.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
#print axioms smoothC_swap
end Leb
