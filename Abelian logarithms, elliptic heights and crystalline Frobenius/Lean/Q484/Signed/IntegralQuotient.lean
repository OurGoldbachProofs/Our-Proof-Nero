import Q484.Signed.Integral
import Q484.Signed.Regularity

namespace Q484.Signed
open PowerSeries Matrix

/-- Lines 3612–3624. The arithmetic quotient v is initially available
only after scalar extension. The integral association produces an
integral representative without assuming that v has integral coefficients. -/
theorem integral_quotient_of_characteristic {R L : Type*} [CommRing R] [IsDomain R]
    [Field L] (φ : R →+* L) (hφ : Function.Injective φ)
    {h ξ c g : PowerSeries R} {v : PowerSeries L} {r : ℕ}
    (hh : PowerSeries.map φ h ≠ 0)
    (hchar : Associated (c * g) (ξ * h))
    (he : v * PowerSeries.map φ h = PowerSeries.map φ (c * g))
    (ho : v.order = r) :
    (∃ w : PowerSeries R, PowerSeries.map φ w = v ∧ w * h = c * g) ∧
    ξ.order = r ∧ ∃ u : Rˣ, coeff r (PowerSeries.map φ ξ) = coeff r v * φ (u : R) := by
  have h0 : h ≠ 0 := fun e => hh (e ▸ map_zero _)
  obtain ⟨u,hu⟩ := hchar.symm
  let w := ξ * (u : PowerSeries R)
  have hw : w * h = c * g := by
    unfold w
    rw [mul_right_comm, hu]
  have ew : PowerSeries.map φ w = v := by
    apply mul_right_cancel₀ hh
    rw [← map_mul, hw, he]
  refine ⟨⟨w, ew, hw⟩, ?_⟩
  rw [← ew] at ho ⊢
  exact integral_characteristic_leading φ hφ h0 (Associated.symm ⟨u,hu⟩) hw ho

end Q484.Signed
