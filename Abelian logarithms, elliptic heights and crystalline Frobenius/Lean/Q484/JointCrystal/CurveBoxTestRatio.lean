import Q484.JointCrystal.CurveBoxRegularFrame

namespace Q484.JointCrystal
open Q484.Crystal
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K}

def curveBoxTestRatio (U Q : W.Point) (e : CurveBoxSectionIso U Q) : W.Point → K :=
  curveBoxImageValue U Q (curveBoxSectionImage U Q e).choose_spec.2.choose

theorem curveBoxTestRatioLaw (U Q : W.Point) (e : CurveBoxSectionIso U Q) :
    CurveBoxTestLaw U Q e (curveBoxTestRatio U Q e) := by
  intro T _ du dq h x a hx ha
  have spec := (curveBoxSectionImage U Q e).choose_spec
  have ex : x = (curveBoxSectionImage U Q e).choose :=
    Subtype.ext (hx.trans spec.1.symm)
  have ea : a = (curveBoxSectionImage U Q e).choose_spec.2.choose := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [← ha,ex]
    exact spec.2.choose_spec
  rw [curveBoxTestRatio,curveBoxImageValue,dif_pos h,ea,
    div_mul_cancel₀ _ (curveBoxSectionTest_ne U Q T h du dq)]

end
end Q484.JointCrystal
