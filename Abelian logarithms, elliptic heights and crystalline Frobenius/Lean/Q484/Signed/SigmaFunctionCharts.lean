import Q484.Signed.SigmaChartFamily
import Q484.Signed.SigmaLaurentOrigin

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal PowerSeries

set_option maxHeartbeats 1400000 in
theorem sigma_function_charts {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [IsAlgClosed K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) {v : PowerSeries K} (d : SigmaFormalChart E v) :
    let u := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)
    let w := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.root E.toAffine.polynomial)
    ∃ F : E.toAffine.Point → E.toAffine.FunctionField →ₐ[K] LaurentSeries K,
      (F 0 u).order = -2 ∧ (F 0 w).order = -3 ∧
      (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation u w ∧
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 u =
        algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v) ∧
      -(F 0 u) / F 0 w = algebraMap (PowerSeries K) (LaurentSeries K) d.t ∧
      ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
        traceExpansion (F (Point.some x y h) u) x ∧ traceExpansion (F (Point.some x y h) w) y := by
  intro u w
  obtain ⟨r,s,hr,hs,he,hv,ht⟩ := sigma_laurent_origin E h1 h3 d
  obtain ⟨F,hu,hw,hf⟩ := sigma_chart_family E E.toAffine.FunctionField r s hr hs
    (by rw [equation_iff]; exact he)
  change F 0 u = r at hu
  change F 0 w = s at hw
  refine ⟨F,hu.symm ▸ hr,hw.symm ▸ hs,?_,?_,?_,hf⟩
  · rw [equation_iff]
    refine (show Function.Injective (F 0) from (F 0).injective) ?_
    simp only [WeierstrassCurve.map, map_add, map_pow, map_mul, AlgHom.commutes, hu, hw]
    exact he
  · rw [hu]
    exact hv
  · rw [hu,hw]
    exact ht

end Q484.Signed
