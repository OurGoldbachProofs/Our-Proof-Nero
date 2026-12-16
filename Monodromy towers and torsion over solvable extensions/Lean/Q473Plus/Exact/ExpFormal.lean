import Q473Plus.Exact.LineUnique
import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem expLine (hr : 0 < (expSeries ℚ_[p] A).radius) (x : A) :
    HasFPowerSeriesAt (fun t : ℚ_[p] => exp (t • x))
      ((expSeries ℚ_[p] A).compContinuousLinearMap
        ((ContinuousLinearMap.id ℚ_[p] ℚ_[p]).smulRight x)) 0 := by
  apply lineSeries (expSeries ℚ_[p] A) exp _ x
  filter_upwards [Metric.eball_mem_nhds (0 : A) hr] with y hy
  simpa only [zero_add] using (hasFPowerSeriesOnBall_exp_of_radius_pos hr).hasSum hy

theorem expLineCoeff (x : A) (n : ℕ) :
    ((expSeries ℚ_[p] A).compContinuousLinearMap
      ((ContinuousLinearMap.id ℚ_[p] ℚ_[p]).smulRight x)).coeff n =
      (n.factorial : ℚ_[p])⁻¹ • x^n := by
  rw [← expSeries_apply_eq]
  simp only [FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    Pi.one_apply,one_smul]

theorem inverseExpFormal (hr : 0 < (expSeries ℚ_[p] A).radius)
    (f : ℚ_[p] → A) (hf : f 0 = 1)
    (P Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (hp : HasFPowerSeriesAt f P 0)
    (hq : HasFPowerSeriesAt (fun t => matrixLog hr (f t)) Q 0) :
    (expSeries ℚ_[p] A).comp Q = P := by
  have e : HasFPowerSeriesAt exp (expSeries ℚ_[p] A) (matrixLog hr (f 0)) := by
    rw [hf,matrixLog_one]
    exact ⟨_,hasFPowerSeriesOnBall_exp_of_radius_pos hr⟩
  have cont : Tendsto f (𝓝 0) (𝓝 1) := by
    rw [← hf]
    exact hp.analyticAt.continuousAt.tendsto
  have he := e.comp (f := fun t : ℚ_[p] => matrixLog hr (f t)) (x := 0) hq
  apply he.eq_formalMultilinearSeries_of_eventually hp
  filter_upwards [cont.eventually (exp_matrixLog hr)] with t ht
  exact ht

end Q473Plus.Exact
