import Mathlib

namespace Q484.Signed
open PowerSeries

/-- Extending the coefficient ring and multiplying by a unit both
preserve the order at the augmentation ideal, including infinite order. -/
theorem iwasawaOrder {p : ℕ} [Fact p.Prime] (ξ : PowerSeries ℤ_[p])
    (φ : Polynomial ℚ_[p])
    (h : Associated (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) ξ)
      (φ : PowerSeries ℚ_[p])) :
    ξ.order = (φ : PowerSeries ℚ_[p]).order := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, order_mul, order_zero_of_isUnit u.isUnit, add_zero]
  apply le_antisymm (le_order_map _)
  apply le_order
  intro i hi
  have hz := coeff_of_lt_order i hi
  rw [coeff_map] at hz
  exact (IsFractionRing.injective ℤ_[p] ℚ_[p]) (hz.trans (map_zero _).symm)

end Q484.Signed
