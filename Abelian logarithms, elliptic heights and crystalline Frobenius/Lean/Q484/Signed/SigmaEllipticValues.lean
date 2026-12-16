import Q484.Signed.SigmaAnalyticChart
import Q484.Signed.SigmaChartValues
import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaPointDisc

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {E : WeierstrassCurve K} {v : PowerSeries K}

/-- The point given by the projective chart [t : -1 : w] on the punctured disk. -/
def SigmaFormalChart.atPoint (d : SigmaFormalChart E v) (x : K) (P : E.toAffine.Point) : Prop :=
  ∃ a b : K, SeriesValue x d.t a ∧ SeriesValue x d.w b ∧ b ≠ 0 ∧
    ∃ h : E.toAffine.Nonsingular (a / b) (-1 / b), P = Point.some _ _ h

theorem SigmaFormalChart.points (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [E.IsElliptic] (d : SigmaFormalChart E v) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ c : K, SeriesValue x v c →
      ∃ P : E.toAffine.Point, d.atPoint x P ∧ sigmaPointX P = (x⁻¹) ^ 2 + c := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨_,_,_,_,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  have ht : coeff 1 d.t = 1 := by
    have hh := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at hh
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using hh
  filter_upwards [sigma_chart_values d.zero_t ht d.equation
    (fun n => (h n).1) (fun n => (h n).2)] with x hx
  intro hn c hv
  obtain ⟨a,b,ha,hb,_,hb0⟩ := hx hn
  obtain ⟨he,eq⟩ := sigma_point_value E h1 h3 ha hb hv hn hb0 d.coordinate d.equation
  rw [he] at eq
  have hs : E.toAffine.Nonsingular (a / b) (-1 / b) := equation_iff_nonsingular.mp eq
  exact ⟨Point.some _ _ hs,⟨a,b,ha,hb,hb0,hs,rfl⟩,he.symm⟩

end Q484.Signed

