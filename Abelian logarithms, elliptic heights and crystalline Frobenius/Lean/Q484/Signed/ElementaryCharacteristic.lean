import Q484.Signed.PseudoElementaryLength

namespace Q484.Signed
open scoped Classical
open UniqueFactorizationMonoid
attribute [local instance] lambdaNormalization

/-- The elementary module is required only after torsion has been established. -/
inductive HasElementaryCharacteristic {p : ℕ} [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] (ξ : PowerSeries ℤ_[p]) : Prop
  | of_model {D : Type} [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
      [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
      (f : M →ₗ[PowerSeries ℤ_[p]] D) {R : Module.End ℤ_[p] D} {ξ₀ : PowerSeries ℤ_[p]}
      (hk : Finite (LinearMap.ker f)) (hc : Finite (D ⧸ LinearMap.range f))
      (model : ElementaryModel p R ξ₀) (hξ : Associated ξ ξ₀) :
      HasElementaryCharacteristic M ξ

theorem HasElementaryCharacteristic.toLocal {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] {ξ : PowerSeries ℤ_[p]} (h : HasElementaryCharacteristic M ξ) :
    IsLocalCharacteristic M ξ := by
  cases h with
  | of_model f hk hc model hξ =>
    have he := localCharacteristic_of_elementary f hk hc model
    have hn : ξ ≠ 0 := by
      intro hz
      obtain ⟨u, hu⟩ := hξ
      exact he.1 (by rw [← hu, hz, zero_mul])
    refine ⟨hn, ?_⟩
    intro q hq P hP hp
    rw [(associated_iff_normalizedFactors_eq_normalizedFactors hn he.1).mp hξ]
    exact he.2 q hq P hp

end Q484.Signed

