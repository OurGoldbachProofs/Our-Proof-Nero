import Q484.JointCrystal.CurveBoxShiftBound
import Q484.JointCrystal.CurveBoxShiftError
import Q484.JointCrystal.CurveBoxShortChord

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1800000

theorem curveBoxShiftPointBound {K : Type} [NormedField K] [IsUltrametricDist K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (ne : P ≠ Q) (op : P ≠ -Q)
    (small : ‖affineCoords W P false‖ ≤ 1) (big : 1 < ‖affineCoords W Q false‖)
    (b c : K) (h : ‖b‖ ≤ 1)
    (hc : ‖c - affineCoords W Q true / affineCoords W Q false‖ ≤ 1) :
    ‖affineCoords W (P+Q) false‖ ≤ 1 ∧ ‖affineCoords W (P+Q) true‖ ≤ 1 ∧
    ‖b + c - (affineCoords W P true - affineCoords W Q true) /
      (affineCoords W P false - affineCoords W Q false)‖ ≤ 1 := by
  have eq (R : W.Point) (hr : R ≠ 0) :
      affineCoords W R true ^ 2 = affineCoords W R false ^ 3 +
        W.a₄ * affineCoords W R false + W.a₆ := by
    have H := affineCoords_curve W R hr
    simp [affineLinear,affineCubic,h₁,h₂,h₃] at H
    linear_combination H
  obtain ⟨neq,_,x,_⟩ := curveBoxShortChord W h₁ h₂ h₃ P Q hp hq ne op
  have nx : affineCoords W Q false ≠ 0 := by
    intro z
    rw [z,norm_zero] at big
    exact (not_lt_of_ge zero_le_one) big
  have slope : (affineCoords W P true - affineCoords W Q true) /
      (affineCoords W P false - affineCoords W Q false) *
      (affineCoords W Q false - affineCoords W P false) =
      affineCoords W Q true / affineCoords W Q false * affineCoords W Q false -
        affineCoords W P true := by
    rw [div_mul_cancel₀ _ nx,← neg_sub (affineCoords W P false),mul_neg,
      div_mul_cancel₀ _ (sub_ne_zero.mpr neq),neg_sub]
  obtain ⟨_,bound,last⟩ := curveBoxShiftBound small (curveBoxShiftY ha hb small (eq P hp))
    h big (curveBoxShiftError ha hb big (eq Q hq)) hc slope
  rw [← x] at bound
  exact ⟨bound,curveBoxShiftY ha hb bound (eq _ (fun e => op (eq_neg_of_add_eq_zero_left e))),last⟩

end Q484.JointCrystal
