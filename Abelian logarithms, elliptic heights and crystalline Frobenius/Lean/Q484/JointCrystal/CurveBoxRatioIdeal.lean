import Q484.JointCrystal.CurveBoxLineIdeal

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Signed
open FractionalIdeal
set_option maxHeartbeats 2600000
noncomputable section

private theorem curveBoxSpanRatio {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (c : L) (l v : R) (hv : v ≠ 0)
    (a b m n : Ideal R) (hl : Ideal.span {l} = a * b * n)
    (he : Ideal.span {v} = n * m)
    (hc : spanSingleton R⁰ c * (a : FractionalIdeal R⁰ L) * b = m) :
    spanSingleton R⁰ (c * algebraMap R L l / algebraMap R L v) = 1 := by
  have hn : algebraMap R L v ≠ 0 := fun e =>
    hv (IsFractionRing.injective R L (e.trans (map_zero _).symm))
  have h : spanSingleton R⁰ (c * algebraMap R L l) = spanSingleton R⁰ (algebraMap R L v) := by
    rw [map_mul, ← coeIdeal_span_singleton, ← coeIdeal_span_singleton, hl, he,
      coeIdeal_mul, coeIdeal_mul, coeIdeal_mul, ← mul_assoc, ← mul_assoc, hc, mul_comm]
  rw [div_eq_mul_inv, map_mul, h, ← map_mul, mul_inv_cancel₀ hn, map_one]

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}

theorem curveBoxRatioIdeal {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) (c : W.FunctionField)
    (hc : spanSingleton W.CoordinateRing⁰ c *
      (sigmaPointIdeal (Point.some x₁ y₁ h₁) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      sigmaPointIdeal (Point.some x₂ y₂ h₂) =
        sigmaPointIdeal (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)) :
    let s := W.slope x₁ x₂ y₁ y₂
    let L := YClass W (linePolynomial x₁ y₁ s)
    let V := XClass W (W.addX x₁ x₂ s)
    spanSingleton W.CoordinateRing⁰ (c * algebraMap W.CoordinateRing W.FunctionField L /
      algebraMap W.CoordinateRing W.FunctionField V) = 1 := by
  intro s L V
  refine curveBoxSpanRatio c L V (XClass_ne_zero _) _ _ _ _ (curveBoxLineIdeal h₁ h₂ hxy) ?_ hc
  have h := sigma_x_ideal_factor (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)
  rw [Point.add_some hxy] at h ⊢
  exact h

end
end Q484.JointCrystal

