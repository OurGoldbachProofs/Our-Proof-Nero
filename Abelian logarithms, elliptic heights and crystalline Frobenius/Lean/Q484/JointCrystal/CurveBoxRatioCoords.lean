import Q484.JointCrystal.CurveBoxRatioPoint

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Signed Q484.Crystal
open FractionalIdeal
set_option maxHeartbeats 2400000

theorem curveBoxRatioCoords {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (U Q : W.Point) (hu : U ≠ 0) (hq : Q ≠ 0)
    (ne : U ≠ Q) (neg : U ≠ -Q) (c : W.FunctionField)
    (hc : spanSingleton W.CoordinateRing⁰ c *
      (sigmaPointIdeal U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      sigmaPointIdeal Q = sigmaPointIdeal (U + Q)) :
    ∃ d : K, d ≠ 0 ∧ c * algebraMap W.CoordinateRing W.FunctionField
        (YClass W (linePolynomial (affineCoords W U false) (affineCoords W U true) (curveBoxSlope W U Q))) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField
        (XClass W (affineCoords W (U+Q) false)) := by
  have hx := (trace_slope_coordinate W Q U hq hu ne neg).symm
  obtain ⟨hr,_⟩ := trace_slope_ball_sum W U Q hu hq neg
  rw [hr,slope_of_X_ne hx]
  cases U with
  | zero => exact (hu rfl).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some x₂ y₂ h₂ =>
      change x₁ ≠ x₂ at hx
      have he := curveBoxRatioConstant h₁ h₂ (fun h => hx h.1) c hc
      dsimp only at he
      rw [slope_of_X_ne hx] at he
      exact he

end Q484.JointCrystal

