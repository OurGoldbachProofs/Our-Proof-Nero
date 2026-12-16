import Q484.Height.BernardiBaseChange
import Q484.Signed.SigmaAnalyticChart

namespace Q484.Height
open PowerSeries Q484.Signed

/-- Coefficient transport of a formal chart does not use continuity. -/
noncomputable def bernardiChartMap {K L : Type*} [NormedField K] [NormedField L]
    (f : K →+* L) {E : WeierstrassCurve K} {P : PowerSeries K}
    (d : SigmaFormalChart E P) : SigmaFormalChart (E.map f) (PowerSeries.map f P) where
  t := PowerSeries.map f d.t
  w := PowerSeries.map f d.w
  zero_t := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, d.zero_t, map_zero]
  zero_w := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, d.zero_w, map_zero]
  tangent := by
    have h := congrArg (PowerSeries.map f) d.tangent
    simp only [bernardi_map_derivative, map_sub, map_one, map_mul, map_pow, map_ofNat,
      PowerSeries.map_C] at h
    exact h
  equation := by
    have h := congrArg (PowerSeries.map f) d.equation
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    exact h
  coordinate := by
    have h := congrArg (PowerSeries.map f) d.coordinate
    simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_X] at h
    exact h

end Q484.Height
