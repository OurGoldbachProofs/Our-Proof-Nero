import Q484.Height.PureRepresentation

namespace Q484.JointCrystal
open Q484.Height
noncomputable section

variable {E D Γ : Type} [AddCommGroup E] [AddCommGroup D] [Group Γ]
  [DistribMulAction Γ E] [DistribMulAction Γ D]
  (N : ℕ) (b : killedBy N E ≃+ ZMod N × ZMod N)
  (c : killedBy N D ≃+ ZMod N × ZMod N)

def doubleLinear (g : Γ) : PureCopies (ZMod N) →ₗ[ZMod N] PureCopies (ZMod N) :=
  ((pureBlock N b g).prodMap (pureBlock N c g)).toZModLinearMap N

theorem doubleLinear_one (X : PureCopies (ZMod N)) : doubleLinear N b c (1 : Γ) X = X :=
  Prod.ext (pureBlock_one N b X.1 (Γ := Γ)) (pureBlock_one N c X.2 (Γ := Γ))

theorem doubleLinear_mul (g k : Γ) (X : PureCopies (ZMod N)) :
    doubleLinear N b c (g*k) X = doubleLinear N b c g (doubleLinear N b c k X) :=
  Prod.ext (pureBlock_mul N b g k X.1) (pureBlock_mul N c g k X.2)

def doublePure :
    Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)) where
  toFun g := {
    toLinearMap := doubleLinear N b c g
    invFun := doubleLinear N b c g⁻¹
    left_inv := by intro x; change doubleLinear N b c g⁻¹ (doubleLinear N b c g x) = x; rw [← doubleLinear_mul, inv_mul_cancel, doubleLinear_one]
    right_inv := by intro x; change doubleLinear N b c g (doubleLinear N b c g⁻¹ x) = x; rw [← doubleLinear_mul, mul_inv_cancel, doubleLinear_one] }
  map_one' := LinearEquiv.ext (doubleLinear_one N b c (Γ := Γ))
  map_mul' g k := LinearEquiv.ext (doubleLinear_mul N b c g k)


theorem doublePure_apply (g : Γ) (X : PureCopies (ZMod N)) :
    doublePure N b c g X = (pureBlock N b g X.1, pureBlock N c g X.2) := rfl

end
end Q484.JointCrystal
