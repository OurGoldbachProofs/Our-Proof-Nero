import Q484.JointCrystal.CurveBoxFractionLinear
import Q484.JointCrystal.CurveBoxTranslateIdeal
import Q484.JointCrystal.CurveBoxAtNeg

namespace Q484.JointCrystal
open Q484.Signed Q484.Crystal
open scoped nonZeroDivisors
open FractionalIdeal
noncomputable section
set_option maxHeartbeats 2200000

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}

abbrev curveBoxIdeal (P : W.Point) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField :=
  sigmaPointIdeal P

abbrev curveBoxTranslate (U Q : W.Point) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField :=
  curveBoxIdeal (U+Q) * (curveBoxIdeal U)⁻¹

abbrev CurveBoxSectionIso (U Q : W.Point) :=
  (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField) ≃ₗ[W.CoordinateRing]
    (curveBoxTranslate U Q : Submodule W.CoordinateRing W.FunctionField)

theorem curveBoxSectionScalar (U Q : W.Point) (e : CurveBoxSectionIso U Q) :
    ∃ f : W.FunctionField, (∀ a : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField),
      (e a : W.FunctionField) = f * (a : W.FunctionField)) ∧
      spanSingleton W.CoordinateRing⁰ f * curveBoxIdeal Q * curveBoxIdeal U =
        curveBoxIdeal (U+Q) := by
  have hn : ∃ a : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField),
      (a : W.FunctionField) ≠ 0 := by
    by_contra! hall
    apply curveBoxPointIdealNe Q
    ext x
    constructor
    · intro hx
      have h : x = 0 := hall ⟨x,hx⟩
      rw [h]
      exact Submodule.zero_mem _
    · intro hx
      have h : x = 0 := by simpa using hx
      rw [h]
      exact Submodule.zero_mem _
  obtain ⟨a,ha⟩ := hn
  obtain ⟨f,hf,he⟩ := curveBoxFractionLinear (curveBoxIdeal Q) (curveBoxTranslate U Q) e a ha
  refine ⟨f,hf,?_⟩
  rw [he]
  exact curveBoxTranslateIdeal U Q

def curveBoxSectionAt (U Q : W.Point) (e : CurveBoxSectionIso U Q)
    (T : W.Point) (z : K) : Prop :=
  ∃ (h : W.Equation (affineCoords W T false) (-(affineCoords W T true)))
    (a b : W.CoordinateRing)
    (x : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField)),
    (x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField b ∧
    (e x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField a ∧
    curveBoxPointEval h b ≠ 0 ∧ curveBoxPointEval h a = z * curveBoxPointEval h b

theorem curveBoxSectionAt.eval (U Q : W.Point) (e : CurveBoxSectionIso U Q)
    (f : W.FunctionField) (hf : ∀ x : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField),
      (e x : W.FunctionField) = f * (x : W.FunctionField))
    (T : W.Point) (z : K) (hz : curveBoxSectionAt U Q e T z) :
    curveBoxAtNeg (W := W) f T z := by
  obtain ⟨h,a,b,x,hx,he,hb,eq⟩ := hz
  exact ⟨h,a,b,by rw [← hx,← hf,he],hb,((div_eq_iff hb).mpr eq).symm⟩

end
end Q484.JointCrystal
