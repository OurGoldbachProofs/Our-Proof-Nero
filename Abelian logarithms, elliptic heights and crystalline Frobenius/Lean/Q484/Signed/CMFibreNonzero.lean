import Q484.Signed.CMActualFibre
import Q484.Signed.SigmaEllipticValues

namespace Q484.Signed
open Filter Topology PowerSeries Q484.Crystal

theorem cm_fibre_nonzero {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, d.atPoint z P → cmFibreS E P ≠ 0 := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨A,B,hA,hB,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  have ht : coeff 1 d.t = 1 := by
    have e := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at e
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using e
  have hw : coeff 1 d.w = 0 := by
    have e := congrArg (coeff 0) dw
    rw [coeff_derivative] at e
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using e
  let c := E.a₂ / 3
  let f := fun n => coeff n d.t + c * coeff n d.w
  have bd (n : ℕ) : ‖f n‖ ≤ (A + ‖c‖ * A) * B^n := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add (h n).1 (mul_le_mul_of_nonneg_left (h n).2 (norm_nonneg _))
  obtain ⟨r,hr,near⟩ := sigma_linear_radius hB (by positivity : 0 < A + ‖c‖ * A) bd
    (by simp [f,coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w]) (by simp [f,ht,hw])
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with z hz
  intro nz P hp
  obtain ⟨a,b,ha,hb,nb,hs,rfl⟩ := hp
  have sum : HasSum (fun n => f n * z^n) (a + c*b) := by
    simpa only [f,add_mul,mul_assoc] using ha.1.add (hb.1.mul_left c)
  have bound := (near z nz (by simpa [Metric.mem_ball] using hz)).2 _ sum
  change -(a/b + c) / (-1/b) ≠ 0
  have e : -(a/b + c) / (-1/b) = a+c*b := by field_simp
  rw [e]
  intro he
  rw [he,zero_sub,norm_neg] at bound
  exact (lt_irrefl _) bound

end Q484.Signed

