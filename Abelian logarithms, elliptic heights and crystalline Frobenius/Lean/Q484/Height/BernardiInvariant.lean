import Q484.Height.BernardiTangent
import Q484.Height.BernardiLogChartEq
import Q484.Height.BernardiChartMap
import Q484.Height.BernardiClassical

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [NormedField K] [CharZero K]

structure BernardiInvariant (E : WeierstrassCurve K) where
  t : PowerSeries K
  w : PowerSeries K
  zero_t : constantCoeff t = 0
  zero_w : constantCoeff w = 0
  nonzero : w ≠ 0
  equation : w = t^3 + C E.a₂*t^2*w + C E.a₄*t*w^2 + C E.a₆*w^3
  invariant : derivative t * w - t * derivative w = -2*w

theorem BernardiInvariant.identify {E : WeierstrassCurve K} (a : BernardiInvariant E)
    {P : PowerSeries K} (d : SigmaFormalChart E P) : a.t = d.t ∧ a.w = d.w :=
  bernardi_log_chart_eq_of_ode d a.t a.w a.zero_t a.zero_w
    (bernardi_tangent _ _ _ _ _ a.equation a.nonzero a.invariant).1 a.equation

theorem BernardiInvariant.curvature {E : WeierstrassCurve K} (a : BernardiInvariant E)
    {P : PowerSeries K} (d : SigmaFormalChart E P) (c : K) (F : PowerSeries K)
    (h : a.w * sigmaCurv F = -(a.t + C c * a.w)*F^2) :
    X^2 * sigmaCurv F = -(1+X^2*(P+C c))*F^2 := by
  have e : (1+X^2*P)*a.w = X^2*a.t := by
    rw [(a.identify d).1,(a.identify d).2,d.coordinate]
  apply mul_left_cancel₀ a.nonzero
  linear_combination X^2*h + F^2*e

theorem bernardi_invariant_classical {E : WeierstrassCurve ℚ} {P : PowerSeries ℚ}
    (d : SigmaFormalChart E P) (a : BernardiInvariant (E.map (algebraMap ℚ ℂ)))
    (c : ℚ) (g : PowerSeries ℂ) (cg : constantCoeff g = 1)
    (dg : constantCoeff (derivative g) = 0)
    (h : a.w * sigmaCurv (X*g) = -(a.t + C (c : ℂ) * a.w)*(X*g)^2) :
    X*g = PowerSeries.map (algebraMap ℚ ℂ) (bernardiSeries (P+C c)) := by
  rw [bernardiSeries_map,map_add,PowerSeries.map_C]
  exact bernardi_classical_unique _ g cg dg
    (a.curvature (bernardiChartMap (algebraMap ℚ ℂ) d) (c : ℂ) _ h)

end Q484.Height
