import Q484.JointCrystal.CurveBoxRatioConstant
import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Crystal
set_option maxHeartbeats 2200000

theorem curveBoxRatioPoint {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (U Q T : W.Point) (hu : U ≠ 0) (hq : Q ≠ 0)
    (ne : U ≠ Q) (neg : U ≠ -Q) (ht : T ≠ 0)
    (sep : affineCoords W T false ≠ affineCoords W (U+Q) false)
    (f : W.FunctionField) (d : K)
    (he : f * algebraMap W.CoordinateRing W.FunctionField
        (YClass W (linePolynomial (affineCoords W U false) (affineCoords W U true) (curveBoxSlope W U Q))) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField
        (XClass W (affineCoords W (U+Q) false)))
    (e : W.Equation (affineCoords W T false) (-(affineCoords W T true)))
    (a b : W.CoordinateRing)
    (hf : f * algebraMap W.CoordinateRing W.FunctionField b = algebraMap W.CoordinateRing W.FunctionField a)
    (hb : curveBoxPointEval e b ≠ 0) :
    curveBoxPointEval e a / curveBoxPointEval e b *
      (curveBoxSlope W U Q + curveBoxSlope W (U+Q) T) = -d := by
  obtain ⟨_,_,_,hY⟩ := curveBoxShortChord W h₁ h₂ h₃ U Q hu hq ne neg
  have h := curveBoxFractionLine e f a b _ _ _ _ d he hf hb
  have rel : -(affineCoords W T true) -
      (curveBoxSlope W U Q * (affineCoords W T false - affineCoords W U false) +
      affineCoords W U true) =
      -(curveBoxSlope W U Q + curveBoxSlope W (U+Q) T) *
        (affineCoords W T false - affineCoords W (U+Q) false) := by
    have m : curveBoxSlope W (U+Q) T * (affineCoords W T false - affineCoords W (U+Q) false) =
        affineCoords W T true - affineCoords W (U+Q) true := by
      rw [curveBoxSlope_comm,curveBoxSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr sep)]
    unfold curveBoxSlope at *
    linear_combination m - hY / 2
  rw [rel,← mul_assoc] at h
  have h' := mul_right_cancel₀ (sub_ne_zero.mpr sep) h
  rw [mul_neg] at h'
  exact neg_eq_iff_eq_neg.mp h'

end Q484.JointCrystal
