import Q484.Signed.ElementaryLength
import Q484.Signed.LengthPseudo

namespace Q484.Signed
open scoped Classical
attribute [local instance] lambdaNormalization

set_option maxHeartbeats 1200000 in
theorem localCharacteristic_of_elementary {p : ℕ} [Fact p.Prime] {M D : Type*}
    [AddCommGroup M] [AddCommGroup D] [Module ℤ_[p] D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    (f : M →ₗ[PowerSeries ℤ_[p]] D)
    (hk : Finite (LinearMap.ker f)) (hc : Finite (D ⧸ LinearMap.range f))
    {R : Module.End ℤ_[p] D} {ξ : PowerSeries ℤ_[p]} (model : ElementaryModel p R ξ) :
    IsLocalCharacteristic M ξ := by
  have h := model.localCharacteristic
  refine ⟨h.1, ?_⟩
  intro q hq P hP he
  have hh : P.height = 1 := by rw [he]; exact lambdaHeight hq
  exact (localLength_pseudo p f hk hc P hh).trans (h.2 q hq P he)

end Q484.Signed
