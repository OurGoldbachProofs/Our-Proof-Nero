import Q484.Signed.SigmaFibres

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Signed
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
set_option maxHeartbeats 1800000

private theorem curveBoxPointCancel {x y : F} (hp : W.Nonsingular x y)
    {A B : Ideal W.CoordinateRing}
    (he : A * XYIdeal W x (Polynomial.C y) = B * XYIdeal W x (Polynomial.C y)) :
    A = B := by
  let u := XYIdeal' (W := W) hp
  have hh := congrArg (fun I : Ideal W.CoordinateRing =>
    (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) he
  simp only [FractionalIdeal.coeIdeal_mul] at hh
  change (A : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * u.val =
    (B : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * u.val at hh
  have h := congrArg (fun t : FractionalIdeal W.CoordinateRing⁰ W.FunctionField => t * u.inv) hh
  simp only [mul_assoc, u.val_inv, mul_one] at h
  exact FractionalIdeal.coeIdeal_inj.mp h

theorem curveBoxLineIdeal [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    YIdeal W (linePolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂)) =
      sigmaPointIdeal (Point.some x₁ y₁ h₁) * sigmaPointIdeal (Point.some x₂ y₂ h₂) *
        sigmaPointIdeal (-(Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)) := by
  rw [Point.add_some hxy]
  have hp := nonsingular_add h₁ h₂ hxy
  apply curveBoxPointCancel hp
  rw [← XYIdeal_mul_XYIdeal h₁.left h₂.left hxy, ← XYIdeal_neg_mul hp]
  simp only [sigmaPointIdeal, Point.neg_some]
  ac_rfl

end Q484.JointCrystal
