import Q484.Signed.SigmaFibres

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine.CoordinateRing Q484.Signed
variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
set_option maxHeartbeats 1200000

theorem curveBoxPointIdealUnit (Q : W.Point) :
    IsUnit (sigmaPointIdeal Q : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  cases Q with
  | zero =>
    rw [sigmaPointIdeal,Ideal.one_eq_top,FractionalIdeal.coeIdeal_top]
    exact isUnit_one
  | some x y h => exact (XYIdeal' (W := W) h).isUnit

theorem curveBoxPointIdealNe (Q : W.Point) :
    (sigmaPointIdeal Q : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
  (curveBoxPointIdealUnit Q).ne_zero

theorem curveBoxTranslateIdeal [DecidableEq K] (U Q : W.Point) :
    (sigmaPointIdeal (U+Q) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      (sigmaPointIdeal U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)⁻¹ *
      sigmaPointIdeal U = sigmaPointIdeal (U+Q) := by
  rw [mul_assoc,mul_comm _ (sigmaPointIdeal U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField),
    (FractionalIdeal.mul_inv_cancel_iff_isUnit W.FunctionField).mpr (curveBoxPointIdealUnit U),mul_one]

end Q484.JointCrystal
