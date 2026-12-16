import Q484.JointCrystal.CurveBoxFractionEval
import Q484.Signed.SigmaFibres
import Q484.Crystal.AffineChart

namespace Q484.JointCrystal
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Q484.Signed Q484.Crystal
noncomputable section

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}

def curveBoxSectionTest (U Q : W.Point) : W.CoordinateRing :=
  XClass W (affineCoords W U false) * XClass W (affineCoords W Q false)

theorem curveBoxSectionTest_X (U : W.Point) :
    XClass W (affineCoords W U false) ∈ sigmaPointIdeal U := by
  cases U with
  | zero => simp [sigmaPointIdeal, Ideal.one_eq_top]
  | some x y h =>
    change XClass W x ∈ Ideal.span {XClass W x, YClass W (Polynomial.C y)}
    exact Ideal.subset_span (by simp)

theorem curveBoxSectionTest_mul (U Q : W.Point) :
    curveBoxSectionTest U Q ∈ sigmaPointIdeal U * sigmaPointIdeal Q :=
  Ideal.mul_mem_mul (curveBoxSectionTest_X U) (curveBoxSectionTest_X Q)

theorem curveBoxSectionTest_mem (U Q : W.Point) :
    curveBoxSectionTest U Q ∈ sigmaPointIdeal U ∧
    curveBoxSectionTest U Q ∈ sigmaPointIdeal Q ∧
    curveBoxSectionTest U Q ∈ sigmaPointIdeal U * sigmaPointIdeal Q := by
  have h := curveBoxSectionTest_mul U Q
  exact ⟨Ideal.mul_le_left h, Ideal.mul_le_right h, h⟩

theorem curveBoxSectionTest_eval (U Q : W.Point) {x y : K} (e : W.Equation x y) :
    curveBoxPointEval e (curveBoxSectionTest U Q) =
      (x - affineCoords W U false) * (x - affineCoords W Q false) := by
  rw [curveBoxSectionTest,map_mul,curveBoxPointEval_X,curveBoxPointEval_X]

theorem curveBoxSectionTest_ne (U Q T : W.Point)
    (e : W.Equation (affineCoords W T false) (-(affineCoords W T true)))
    (hu : affineCoords W T false ≠ affineCoords W U false)
    (hq : affineCoords W T false ≠ affineCoords W Q false) :
    curveBoxPointEval e (curveBoxSectionTest U Q) ≠ 0 := by
  rw [curveBoxSectionTest_eval]
  exact mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hq)

end
end Q484.JointCrystal
