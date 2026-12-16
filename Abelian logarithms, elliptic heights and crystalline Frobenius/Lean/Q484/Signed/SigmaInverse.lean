import Q484.Signed.SigmaAnalyticChart
import Q484.Local.FlowBall
import Q484.Local.SeriesVelocity
import Q484.Geometry.InverseCoordinates

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] {E : WeierstrassCurve K} {v : PowerSeries K}

noncomputable def SigmaFormalChart.parameter (d : SigmaFormalChart E v) (x : K) :=
  ∑' n : ℕ, coeff n d.t * x ^ n

theorem SigmaFormalChart.inverse (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) :
    AnalyticAt K d.parameter 0 ∧ HasDerivAt d.parameter 1 0 ∧ d.parameter 0 = 0 ∧
    ∃ s : K → K, AnalyticAt K s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, d.parameter (s x) = x) ∧
      (∀ᶠ x in 𝓝 0, s (d.parameter x) = x) ∧
      ∃ r : ℝ, 0 < r ∧ Set.InjOn d.parameter (Metric.ball 0 r) := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨A,B,_,hb,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w
    d.zero_t d.zero_w d.tangent dw
  have hg (n : ℕ) : ‖coeff n d.t‖ * B⁻¹ ^ n ≤ A := by
    refine (mul_le_mul_of_nonneg_right (h n).1 (by positivity : 0 ≤ B⁻¹ ^ n)).trans ?_
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hb.ne', one_pow, mul_one]
  have ball := Q484.Local.flowBall (fun n => coeff n d.t) (inv_pos.mpr hb) hg
  have ha : AnalyticAt K d.parameter 0 := ball.hasFPowerSeriesAt.analyticAt
  have h1 : coeff 1 d.t = 1 := by
    have h' := congrArg constantCoeff d.tangent
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h'
    simpa [d.zero_t, d.zero_w] using h'
  have hd : HasDerivAt d.parameter 1 0 := by
    have hv := Q484.Local.seriesVelocity ball
    rw [h1] at hv
    exact hv
  have hz : d.parameter 0 = 0 := by
    unfold parameter
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff, d.zero_t]
    · intro n hn
      rw [zero_pow hn, mul_zero]
  have hstrict : HasStrictFDerivAt d.parameter (ContinuousLinearMap.id K K) 0 := by
    have he : fderiv K d.parameter 0 = ContinuousLinearMap.id K K := by
      rw [hd.hasFDerivAt.fderiv]
      ext
      simp
    exact he ▸ ha.hasStrictFDerivAt
  obtain ⟨s,_,hs,hr,hl,han⟩ := Q484.Geometry.inverse_coordinates hz hstrict
  obtain ⟨r,hpos,hsub⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨ha,hd,hz,s,han ha,hs,hr,hl,r,hpos,?_⟩
  intro x hx y hy he
  exact (show s (d.parameter x) = x from hsub hx).symm.trans
    ((congrArg s he).trans (hsub hy))

end Q484.Signed


