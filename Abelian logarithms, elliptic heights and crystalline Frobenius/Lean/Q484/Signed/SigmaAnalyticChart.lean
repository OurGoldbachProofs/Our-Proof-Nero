import Q484.Signed.SigmaODEEquation
import Q484.Signed.SigmaODEExistence
import Q484.Signed.SigmaODEParity
import Q484.Signed.SigmaODERadius
import Q484.Signed.SigmaChartODE
import Q484.Signed.SigmaChartRadius
import Q484.Signed.SigmaPadicDisc

namespace Q484.Signed
open PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

structure SigmaFormalChart (E : WeierstrassCurve K) (v : PowerSeries K) where
  t : PowerSeries K
  w : PowerSeries K
  zero_t : constantCoeff t = 0
  zero_w : constantCoeff w = 0
  tangent : derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2
  equation : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3
  coordinate : (1 + X ^ 2 * v) * w = X ^ 2 * t

theorem sigma_formal_chart_exists (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∃ v, Nonempty (SigmaFormalChart E v) := by
  obtain ⟨t,w,ht,hw,dt,dw⟩ := sigma_chart_ode_exists E
  have he := sigma_ode_equation E t w ht hw dt dw
  obtain ⟨⟨u,hu,hu',hu0⟩,hw'⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ t w ht hw
    (by rw [dt]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  obtain ⟨v,_,hv⟩ := sigma_ode_regular E h1 h3 hu hu0 hu' hw hw' he
  exact ⟨v,⟨⟨t,w,ht,hw,dt,he,hv⟩⟩⟩

theorem sigma_formal_chart_unique (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∃! v, Nonempty (SigmaFormalChart E v) := by
  obtain ⟨v,⟨d⟩⟩ := sigma_formal_chart_exists E h1 h3
  refine ⟨v,⟨d⟩,?_⟩
  rintro u ⟨e⟩
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  have ew := sigma_chart_derivative_w E e.t e.w e.zero_t e.zero_w e.equation e.tangent
  obtain ⟨ht,hw⟩ := sigma_chart_ode_unique E e.t e.w d.t d.w
    e.zero_t e.zero_w e.tangent ew d.zero_t d.zero_w d.tangent dw
  have hn : d.w ≠ 0 := by
    intro hz
    have ht0 := d.coordinate
    rw [hz,mul_zero] at ht0
    have hz' := (mul_eq_zero.mp ht0.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h := d.tangent
    simp [hz,hz'] at h
  have he := e.coordinate
  rw [ht,hw,← d.coordinate] at he
  exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero)
    (add_left_cancel (mul_right_cancel₀ hn he))

theorem SigmaFormalChart.bounds (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v) :
    sigmaEven v ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n, ‖coeff n v‖ ≤ A * B ^ n := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨⟨u,hu,hu',hu0⟩,hw'⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w
    (by rw [d.tangent]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  have ht : coeff 1 d.t = 1 := by
    change coeff (0 + 1) d.t = 1
    rw [hu,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,hu0]
  obtain ⟨u₀,hw,hw₀⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w ht d.equation
  obtain ⟨v',hev,hv⟩ := sigma_ode_regular E h1 h3 hu hu0 hu' d.zero_w hw' d.equation
  have hn : d.w ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
      (fun e => one_ne_zero (by rw [← hw₀,e,map_zero]))
  have eq := mul_right_cancel₀ hn (d.coordinate.trans hv.symm)
  have ev : v = v' := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) (add_left_cancel eq)
  obtain ⟨_,_,_,_,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  exact ⟨ev.symm ▸ hev, sigma_chart_radius (fun n => (h n).1) (fun n => (h n).2)
    d.coordinate hw hw₀⟩

theorem sigma_bernardi_exists (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∃ v, Nonempty (SigmaFormalChart E v) ∧
      ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S, SeriesValue x (bernardiSeries v) S ∧
        ‖S - x‖ < ‖x‖ := by
  obtain ⟨v,⟨d⟩⟩ := sigma_formal_chart_exists E h1 h3
  obtain ⟨he,_,_,_,_,h⟩ := d.bounds p h1 h3
  exact ⟨v,⟨d⟩,bernardi_local p he h⟩

end Q484.Signed

