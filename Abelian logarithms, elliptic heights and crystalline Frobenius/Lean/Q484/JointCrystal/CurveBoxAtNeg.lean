import Q484.JointCrystal.CurveBoxRatioPoint

namespace Q484.JointCrystal
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Crystal
set_option maxHeartbeats 2200000

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}

def curveBoxAtNeg (f : W.FunctionField) (T : W.Point) (z : K) : Prop :=
  ∃ (e : W.Equation (affineCoords W T false) (-(affineCoords W T true)))
    (a b : W.CoordinateRing),
    f * algebraMap W.CoordinateRing W.FunctionField b = algebraMap W.CoordinateRing W.FunctionField a ∧
    curveBoxPointEval e b ≠ 0 ∧ z = curveBoxPointEval e a / curveBoxPointEval e b

theorem curveBoxAtNeg.ratio [CharZero K] [DecidableEq K]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (U Q T : W.Point) (hu : U ≠ 0) (hq : Q ≠ 0)
    (ne : U ≠ Q) (neg : U ≠ -Q) (ht : T ≠ 0)
    (sep : affineCoords W T false ≠ affineCoords W (U+Q) false)
    (f : W.FunctionField) (d z : K)
    (he : f * algebraMap W.CoordinateRing W.FunctionField
        (YClass W (linePolynomial (affineCoords W U false) (affineCoords W U true) (curveBoxSlope W U Q))) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField
        (XClass W (affineCoords W (U+Q) false)))
    (atNeg : curveBoxAtNeg (W := W) f T z) :
    z * (curveBoxSlope W U Q + curveBoxSlope W (U+Q) T) = -d := by
  obtain ⟨e,a,b,hf,hb,rfl⟩ := atNeg
  exact curveBoxRatioPoint h₁ h₂ h₃ U Q T hu hq ne neg ht sep f d he e a b hf hb

end Q484.JointCrystal
