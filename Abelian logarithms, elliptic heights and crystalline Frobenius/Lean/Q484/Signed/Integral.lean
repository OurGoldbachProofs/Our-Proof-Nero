import Q484.Signed.Characteristic

namespace Q484.Signed
open PowerSeries

/- Recover a unit over the original coefficient ring from the characteristic
ideal identity there. The leading degree and the arithmetic leading coefficient
can be read after embedding into a field. -/
theorem integral_characteristic_leading {R L : Type*} [CommRing R] [IsDomain R]
    [Field L] (φ : R →+* L) (hφ : Function.Injective φ)
    {h ξ v c g : PowerSeries R} {r : ℕ} (hh : h ≠ 0)
    (hchar : Associated (c * g) (ξ * h)) (he : v * h = c * g)
    (ho : (PowerSeries.map φ v).order = r) :
    ξ.order = r ∧ ∃ u : Rˣ,
      coeff r (PowerSeries.map φ ξ) = coeff r (PowerSeries.map φ v) * φ (u : R) := by
  obtain ⟨hn, hv⟩ := PowerSeries.order_eq_nat.mp ho
  have hor : v.order = r := by
    apply PowerSeries.order_eq_nat.mpr
    constructor
    · intro hz
      exact hn (by rw [PowerSeries.coeff_map, hz, map_zero])
    · intro k hk
      apply hφ
      rw [map_zero, ← PowerSeries.coeff_map]
      exact hv k hk
  obtain ⟨hξ, u, hu⟩ := characteristic_transfer hh hchar he hor
  exact ⟨hξ, u, by rw [PowerSeries.coeff_map, PowerSeries.coeff_map, hu, map_mul]⟩

end Q484.Signed
