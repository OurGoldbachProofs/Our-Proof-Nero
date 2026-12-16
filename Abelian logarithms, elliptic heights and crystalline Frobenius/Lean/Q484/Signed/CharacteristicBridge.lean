import Q484.Signed.CharacteristicUnique
import Q484.Signed.ElementaryCharacteristic

namespace Q484.Signed
open scoped Classical
attribute [local instance] lambdaNormalization

/-- A generator specified by its valuations can be used with any
chosen elementary decomposition of the same module. -/
theorem elementary_characteristic_iff {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    {D : Type} [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    (f : M →ₗ[PowerSeries ℤ_[p]] D) {R : Module.End ℤ_[p] D} {ξ₀ : PowerSeries ℤ_[p]}
    (hk : Finite (LinearMap.ker f)) (hc : Finite (D ⧸ LinearMap.range f))
    (model : ElementaryModel p R ξ₀) (ξ : PowerSeries ℤ_[p]) :
    HasElementaryCharacteristic M ξ ↔ IsLocalCharacteristic M ξ := by
  refine ⟨fun h => h.toLocal, fun h => ?_⟩
  exact .of_model f hk hc model (h.associated (localCharacteristic_of_elementary f hk hc model))

end Q484.Signed
