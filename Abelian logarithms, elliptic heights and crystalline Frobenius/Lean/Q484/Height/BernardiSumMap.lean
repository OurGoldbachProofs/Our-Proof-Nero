import Q484.Height.BernardiSeriesMap
import Q484.Height.BernardiDisc

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

variable {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [CharZero K]

theorem bernardi_series_value_map {P : PowerSeries ℚ_[p]} {x a : ℚ_[p]}
    (h : SeriesValue x P a) :
    SeriesValue (algebraMap ℚ_[p] K x) (PowerSeries.map (algebraMap ℚ_[p] K) P)
      (algebraMap ℚ_[p] K a) := by
  constructor
  · have e : HasSum (fun n : ℕ => algebraMap ℚ_[p] K (coeff n P * x ^ n))
        (algebraMap ℚ_[p] K a) :=
      h.1.map (algebraMap ℚ_[p] K).toAddMonoidHom (continuous_algebraMap ℚ_[p] K)
    simpa only [coeff_map,map_mul,map_pow] using e
  · simpa only [coeff_map,← map_pow,← map_mul,norm_algebraMap'] using h.2

theorem bernardi_sum_map {P : PowerSeries ℚ_[p]} {x a : ℚ_[p]}
    (h : SeriesValue x (bernardiSeries P) a) :
    bernardiSum (PowerSeries.map (algebraMap ℚ_[p] K) P) (algebraMap ℚ_[p] K x) =
      algebraMap ℚ_[p] K (bernardiSum P x) := by
  have e := bernardi_series_value_map K h
  rw [bernardiSeries_map] at e
  unfold bernardiSum
  rw [h.1.tsum_eq,e.1.tsum_eq]

end Q484.Height
