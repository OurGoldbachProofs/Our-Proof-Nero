import Q484.Height.BernardiSeriesAdd

namespace Q484.Height
open PowerSeries

section
variable {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)

theorem bernardiTaylor_map (σ : PowerSeries K) (u : K) :
    PowerSeries.map (PowerSeries.map f) (bernardiTaylor σ u) =
      bernardiTaylor (PowerSeries.map f σ) (f u) := by
  ext i n
  simp only [coeff_map, bernardiTaylor_coeff, map_mul, map_pow, map_natCast]

theorem bernardi_map_derivative (σ : PowerSeries K) :
    PowerSeries.map f (derivative σ) = derivative (PowerSeries.map f σ) := by
  ext i
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_one, map_natCast]

theorem bernardi_map_rescale (u : K) (σ : PowerSeries K) :
    PowerSeries.map f (rescale u σ) = rescale (f u) (PowerSeries.map f σ) := by
  ext i
  simp only [coeff_map, coeff_rescale, map_mul, map_pow]

private theorem bernardi_map_injective (hf : Function.Injective f) :
    Function.Injective (PowerSeries.map f) := by
  intro σ τ h
  ext n
  apply hf
  rw [← coeff_map, ← coeff_map, h]
end

theorem reciprocalFactor_map_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (σ : PowerSeries K) (u v : K) :
    ReciprocalFactor (PowerSeries.map f σ) (f u) (f v) ↔ ReciprocalFactor σ u v := by
  have hi := bernardi_map_injective (PowerSeries.map f) (bernardi_map_injective f f.injective)
  unfold ReciprocalFactor
  rw [← hi.eq_iff]
  simp only [map_mul, map_add, map_sub, map_zero, map_neg, PowerSeries.map_C,
    bernardi_map_rescale, bernardi_map_derivative, bernardiTaylor_map]

end Q484.Height

