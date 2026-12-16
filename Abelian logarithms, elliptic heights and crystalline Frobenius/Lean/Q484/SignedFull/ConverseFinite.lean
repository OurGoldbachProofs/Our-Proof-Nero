import Q484.Signed.ElementaryCharacteristic
import Q484.Signed.SelmerFiniteTransfer

namespace Q484.Signed

theorem converse_model_finite {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D] {E : Module.End ℤ_[p] D} {ξ : PowerSeries ℤ_[p]}
    (model : ElementaryModel p E ξ) : Module.Finite (PowerSeries ℤ_[p]) D := by
  induction model with
  | primary E hE n e => exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  | distinguished hf E R e hE hR tail ih =>
    letI := ih
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem converse_finite_at_rank {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] {ξ : PowerSeries ℤ_[p]} {r : ℕ}
    (presentation : Module.IsTorsion (PowerSeries ℤ_[p]) M → HasElementaryCharacteristic M ξ)
    (zero : ¬ Module.IsTorsion (PowerSeries ℤ_[p]) M → ξ = 0)
    (order : ξ.order = r) : Module.Finite (PowerSeries ℤ_[p]) M := by
  have ht : Module.IsTorsion (PowerSeries ℤ_[p]) M := by
    by_contra h
    rw [zero h] at order
    simp at order
  cases presentation ht with
  | of_model f hk hc model hξ =>
    have := converse_model_finite model
    have _hker := hk
    exact selmerFiniteOfKerRange f

end Q484.Signed
