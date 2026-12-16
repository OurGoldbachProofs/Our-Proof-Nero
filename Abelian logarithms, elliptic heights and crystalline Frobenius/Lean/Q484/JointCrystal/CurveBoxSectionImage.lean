import Q484.JointCrystal.CurveBoxSectionTest
import Q484.JointCrystal.CurveBoxSectionScalar

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open WeierstrassCurve.Affine.CoordinateRing Q484.Signed Q484.Crystal
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}

theorem curveBoxSectionImage (U Q : W.Point) (e : CurveBoxSectionIso U Q) :
    ∃ x : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField),
      (x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField (curveBoxSectionTest U Q) ∧
      ∃ a : W.CoordinateRing, (e x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField a := by
  let X := fun P : W.Point => XClass W (affineCoords W P false)
  let ι := algebraMap W.CoordinateRing W.FunctionField
  have hx (P : W.Point) : ι (X P) ∈ curveBoxIdeal P :=
    (FractionalIdeal.mem_coeIdeal W.CoordinateRing⁰).mpr ⟨X P,curveBoxSectionTest_X P,rfl⟩
  let y : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField) := ⟨ι (X Q),hx Q⟩
  have hy : (e y : W.FunctionField) ∈ curveBoxTranslate U Q := (e y).property
  have he := FractionalIdeal.mul_mem_mul hy (hx U)
  have hprod : curveBoxTranslate U Q * curveBoxIdeal U = curveBoxIdeal (U+Q) :=
    curveBoxTranslateIdeal U Q
  rw [hprod] at he
  obtain ⟨a,_,ha⟩ := (FractionalIdeal.mem_coeIdeal W.CoordinateRing⁰).mp he
  refine ⟨X U • y,?_,a,?_⟩
  · change X U • ι (X Q) = ι (X U * X Q)
    rw [Algebra.smul_def,map_mul]
  · rw [map_smul]
    change X U • (e y : W.FunctionField) = ι a
    rw [Algebra.smul_def,mul_comm]
    exact ha.symm

end Q484.JointCrystal
