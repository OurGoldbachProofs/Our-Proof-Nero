import Q484.Signed.SigmaAnalyticChart

namespace Q484.Height
open PowerSeries Q484.Signed

theorem bernardi_log_chart_eq_of_ode {K : Type*} [NormedField K] [CharZero K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v)
    (t w : PowerSeries K) (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (dt : derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2)
    (eqn : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3) :
    t = d.t ∧ w = d.w :=
  sigma_chart_ode_unique E t w d.t d.w ht hw dt
    (sigma_chart_derivative_w E t w ht hw eqn dt) d.zero_t d.zero_w d.tangent
    (sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent)

theorem bernardi_log_chart_eq {K : Type*} [NormedField K] [CharZero K]
    {E : WeierstrassCurve K} {u v : PowerSeries K}
    (d : SigmaFormalChart E u) (e : SigmaFormalChart E v) :
    d.t = e.t ∧ d.w = e.w ∧ u = v := by
  obtain ⟨ht,hw⟩ := bernardi_log_chart_eq_of_ode e d.t d.w
    d.zero_t d.zero_w d.tangent d.equation
  refine ⟨ht,hw,?_⟩
  have hn : e.w ≠ 0 := by
    intro hz
    have ht0 := e.coordinate
    rw [hz,mul_zero] at ht0
    have hz' := (mul_eq_zero.mp ht0.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h := e.tangent
    simp [hz,hz'] at h
  have he := d.coordinate
  rw [ht,hw,← e.coordinate] at he
  exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero)
    (add_left_cancel (mul_right_cancel₀ hn he))

end Q484.Height
