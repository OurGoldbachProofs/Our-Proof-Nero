import Mathlib
open Real Set MeasureTheory Filter Topology
namespace Leb
noncomputable section

def eulerRem (t : ℝ) := 1/t - Real.cos (t/2) / Real.sin (t/2) / 2
private def primitive (t : ℝ) := -Real.log (Real.sinc (t/2))

private theorem analytic_primitive {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    AnalyticAt ℝ primitive t := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.sinc (x/2)) t := by
    rw [Real.sinc_eq_dslope]
    exact (Real.analyticAt_sin.dslope 0).comp (f := fun x : ℝ => x/2) (by fun_prop)
  exact (h.log (Real.sinc_pos (by
    change |t / 2| < π
    rw [abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
    linarith [ht.2, Real.pi_pos]))).neg

private theorem primitive_deriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    HasDerivAt primitive (eulerRem t) t := by
  by_cases h : t = 0
  · subst t
    have d := (analytic_primitive ht).differentiableAt.hasDerivAt
    have d' : HasDerivAt primitive (deriv primitive 0 * (-1)) 0 := by
      have hneg : HasDerivAt primitive (deriv primitive 0) (-(0 : ℝ)) := by simpa using d
      have e : primitive ∘ (fun x : ℝ => -x) = primitive := by
        funext x
        simp [primitive, neg_div, Real.sinc_neg]
      simpa only [e] using hneg.comp 0 (hasDerivAt_neg' (0 : ℝ))
    apply d.congr_deriv
    simp [eulerRem]
    linarith [d.unique d']
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hp) (show t/2 < π by linarith [ht.2, Real.pi_pos])
  have hh := (hasDerivAt_id' t).div_const 2
  have hd := ((hh.sin.fun_div hh (half_pos hp).ne').log
    (div_pos hs (half_pos hp)).ne').neg
  apply HasDerivAt.congr_of_eventuallyEq _ (f := fun x : ℝ => -Real.log (Real.sin (x/2)/(x/2))) (by
    filter_upwards [lt_mem_nhds hp] with x hx
    simp [primitive, Real.sinc_of_ne_zero (half_pos hx).ne'])
  apply hd.congr_deriv
  unfold eulerRem
  field_simp
  ring

theorem euler_rem_cont : ContinuousOn eulerRem (Icc 0 Real.pi) := by
  apply ContinuousOn.congr (f := deriv primitive) (fun t ht => (analytic_primitive ht).deriv.continuousAt.continuousWithinAt)
  exact fun t ht => (primitive_deriv ht).deriv.symm

theorem euler_rem_int : (∫ t in (0:ℝ)..Real.pi, eulerRem t) = Real.log (Real.pi / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive)
    (fun x hx => primitive_deriv (by rwa [uIcc_of_le Real.pi_pos.le] at hx))
    (euler_rem_cont.intervalIntegrable_of_Icc Real.pi_pos.le)]
  simp [primitive, Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne', Real.sin_pi_div_two,
    one_div]
  rw [← Real.log_inv, inv_div]
#print axioms euler_rem_int
#print axioms euler_rem_cont
end
end Leb
