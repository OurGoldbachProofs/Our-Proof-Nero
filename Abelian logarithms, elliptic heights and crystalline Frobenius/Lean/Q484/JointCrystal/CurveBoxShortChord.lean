import Q484.Crystal.TraceSlopeBallSum
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

include h₁ h₂ h₃

theorem curveBoxShortEqn (P : W.Point) (hp : P ≠ 0) :
    (2 * affineCoords W P true)^2 = 4 * affineCoords W P false ^ 3 -
      (-4 * W.a₄) * affineCoords W P false - (-4 * W.a₆) := by
  have he := affineCoords_curve W P hp
  simp [affineLinear,affineCubic,h₁,h₂,h₃] at he
  linear_combination 4 * he

theorem curveBoxShortChord [DecidableEq K] (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ne : P ≠ Q) (neg : P ≠ -Q) :
    let m := (affineCoords W P true - affineCoords W Q true) /
      (affineCoords W P false - affineCoords W Q false)
    affineCoords W P false ≠ affineCoords W Q false ∧
    2 * affineCoords W Q true - 2 * affineCoords W P true =
      2 * m * (affineCoords W Q false - affineCoords W P false) ∧
    affineCoords W (P+Q) false = m^2 - affineCoords W P false - affineCoords W Q false ∧
    2 * affineCoords W (P+Q) true = -(2 * affineCoords W P true) -
      2 * m * (affineCoords W (P+Q) false - affineCoords W P false) := by
  have hx := (trace_slope_coordinate W Q P hq hp ne neg).symm
  obtain ⟨hr,ht⟩ := trace_slope_ball_sum W P Q hp hq neg
  rw [slope_of_X_ne hx] at hr ht
  dsimp only
  refine ⟨hx,?_,?_,?_⟩
  · have h := sub_ne_zero.mpr hx
    field_simp
    <;> ring
  · rw [hr,addX,h₁,h₂]
    ring
  · rw [ht,hr,addY,negAddY,negY,h₁,h₃]
    ring

end Q484.JointCrystal
