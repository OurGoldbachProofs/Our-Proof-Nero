import Q484.Crystal.TraceTransportExpand

namespace Q484.Crystal
open MvPowerSeries
variable {σ R K n : Type*} [CommRing R] [CommRing K]

theorem trace_transport_power_deriv_map (φ : R →+* K) (i : σ) (f : MvPowerSeries σ R) :
    pderiv i (MvPowerSeries.map φ f) = MvPowerSeries.map φ (pderiv i f) := by
  ext d
  simp only [coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem trace_transport_power_map_injective (φ : R →+* K) (hφ : Function.Injective φ) :
    Function.Injective (MvPowerSeries.map (σ := σ) φ) := by
  intro f g h
  ext d
  apply hφ
  simpa only [coeff_map] using congrArg (coeff d) h

theorem trace_transport_power_deriv_matrix (φ : R →+* K) (i : σ)
    (P : Matrix n n (MvPowerSeries σ R)) :
    (P.map (MvPowerSeries.map φ)).map (pderiv i) =
      (P.map (pderiv i)).map (MvPowerSeries.map φ) := by
  apply Matrix.ext
  intro j k
  exact trace_transport_power_deriv_map φ i (P j k)

end Q484.Crystal
