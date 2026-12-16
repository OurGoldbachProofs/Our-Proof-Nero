import Q473Plus.TateLinear

namespace Q473Plus
open Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

noncomputable def integralMap (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) : (I → ℤ_[p]) →ₗ[ℤ_[p]] (J → ℤ_[p]) where
  toAddHom := (coordMap E F f).toAddHom
  map_smul' c x := integral_additive_linear (coordMap E F f) c x

theorem integralMap_comp (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (h : ∀ x, u (f x) = p • x) :
    (integralMap F E u).comp (integralMap E F f) = (p : ℤ_[p]) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.smul_apply,LinearMap.id_apply,Nat.cast_smul_eq_nsmul]
  exact coord_comp E F f u h v

end Q473Plus
