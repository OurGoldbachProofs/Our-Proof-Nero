import Q484.JointCrystal.CurveBoxRatioIdeal
import Q484.JointCrystal.CurveBoxUnitConstant
import Q484.JointCrystal.CurveBoxFractionEval

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Signed
open FractionalIdeal
set_option maxHeartbeats 2200000

theorem curveBoxRatioConstant {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {x₁ x₂ y₁ y₂ : K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) (c : W.FunctionField)
    (hc : spanSingleton W.CoordinateRing⁰ c *
      (sigmaPointIdeal (Point.some x₁ y₁ h₁) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      sigmaPointIdeal (Point.some x₂ y₂ h₂) =
        sigmaPointIdeal (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)) :
    let s := W.slope x₁ x₂ y₁ y₂
    let L := YClass W (linePolynomial x₁ y₁ s)
    let V := XClass W (W.addX x₁ x₂ s)
    ∃ k : K, k ≠ 0 ∧ c * algebraMap W.CoordinateRing W.FunctionField L =
      algebraMap K W.FunctionField k * algebraMap W.CoordinateRing W.FunctionField V := by
  intro s L V
  obtain ⟨k,hk,he⟩ := curveBoxUnitSpanConstant W _ (curveBoxRatioIdeal h₁ h₂ hxy c hc)
  have hv : algebraMap W.CoordinateRing W.FunctionField V ≠ 0 := fun e =>
    XClass_ne_zero _ (IsFractionRing.injective W.CoordinateRing W.FunctionField
      (e.trans (map_zero _).symm))
  exact ⟨k,hk,(div_eq_iff hv).mp he⟩

end Q484.JointCrystal
