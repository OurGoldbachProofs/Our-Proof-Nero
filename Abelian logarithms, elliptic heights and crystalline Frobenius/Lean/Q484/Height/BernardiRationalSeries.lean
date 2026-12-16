import Q484.Height.BernardiUniversal
import Q484.Height.BernardiSeriesMap

namespace Q484.Height
open PowerSeries Q484.Signed

/-- The auxiliary complex identity is independent of the evaluation
field. Only coefficients in the rational equation are transported. -/
theorem bernardi_rational_series {K : Type*} [Field K] [CharZero K]
    (P : PowerSeries ℚ) (b : ℤ)
    (fw : ∀ a d : ℂ, ReciprocalFactor
      (PowerSeries.map (algebraMap ℚ ℂ) (bernardiSeries (P+C ((b : ℚ)/12)))) a d)
    (u v : K) :
    ReciprocalFactor (PowerSeries.map (RingHom.id K)
      (bernardiSeries (PowerSeries.map (algebraMap ℚ K) P+C ((b : K)/12)))) u v := by
  have e := bernardi_universal _ fw u v
  rw [bernardiSeries_map, map_add, PowerSeries.map_C, map_div₀, map_intCast, map_ofNat] at e
  have hi (f : PowerSeries K) : PowerSeries.map (RingHom.id K) f = f := by
    ext n
    rw [coeff_map]
    rfl
  rw [hi]
  exact e

end Q484.Height
