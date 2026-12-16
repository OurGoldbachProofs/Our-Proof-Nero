import Q484.Signed.InversionOrder

namespace Q484.Signed
open PowerSeries

/-- Inverting the topological generator preserves the integral unit
ambiguity of each arithmetic leading term. -/
theorem integral_inversion_leading {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (φ : R →+* L) {u : PowerSeries R} (hu : (1 + X) * u = 1)
    {ξ : PowerSeries R} {a : L} {r : ℕ}
    (h : ξ.order = r ∧ ∃ v : Rˣ, coeff r (PowerSeries.map φ ξ) = a * φ (v : R)) :
    PowerSeries.order (PowerSeries.subst (u - 1) ξ) = r ∧
      ∃ v : Rˣ, coeff r (PowerSeries.map φ (PowerSeries.subst (u - 1) ξ)) =
        a * φ (v : R) := by
  obtain ⟨ho,v,hv⟩ := h
  obtain ⟨he,hc⟩ := inversion_order hu ξ
  refine ⟨he.trans ho, v * (-1 : Rˣ) ^ r, ?_⟩
  rw [PowerSeries.coeff_map, hc r ho, map_mul, ← PowerSeries.coeff_map, hv,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_mul]
  ring

end Q484.Signed
