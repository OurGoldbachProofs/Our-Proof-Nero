import Q484.SignedFull.NormalizeClass

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/-- The two arithmetic coordinates are computed in the same field of fractions,
with the same generator for the quotient by κ. -/
theorem sprung_fraction_class {p : ℕ} [Fact p.Prime]
    {L F : Type*} [Field L] [Field F] (φ : ℤ_[p] →+* L)
    (ι : PowerSeries L →+* F) (hinj : Function.Injective ι)
    {M D : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (κ : M) (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (h g : PowerSeries ℤ_[p]) (e : ℕ) (roots : Fin 2 → L)
    (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (V Z f : Fin 2 → PowerSeries L)
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) =
      C (φ ((p : ℤ_[p]) ^ e)) * f i)
    (hh : PowerSeries.map φ h ≠ 0)
    (fraction : ∀ i, ι (V i) =
      ι (C (φ ((p : ℤ_[p]) ^ e))) * ι (Z i) * ι (PowerSeries.map φ g) /
        ι (PowerSeries.map φ h))
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j =
      f 0 * sprungColumns H roots 0 j + f 1 * sprungColumns H roots 1 j) :
    ∃ z : Fin 2 → PowerSeries L,
      (∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * PowerSeries.map φ h =
        z j * PowerSeries.map φ g) ∧
      (∀ j, z j = C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j) ∧
      z = (fun i => PowerSeries.map φ (col i (restriction κ))) ᵥ* sprungColumns H roots := by
  refine sprung_same_class φ κ restriction col h g e roots H V Z f coleman ?_ decomp
  intro i
  apply hinj
  simp only [map_mul]
  exact (eq_div_iff ((map_ne_zero_iff ι hinj).mpr hh)).mp (fraction i)

end Q484.Signed
