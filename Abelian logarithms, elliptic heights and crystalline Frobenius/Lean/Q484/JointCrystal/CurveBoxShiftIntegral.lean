import Q484.JointCrystal.CurveBoxShiftPointBound
import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal IsUltrametricDist
set_option maxHeartbeats 1800000

theorem curveBoxShiftIntegral {K : Type} [NormedField K] [IsUltrametricDist K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (P Q : W.Point) (hp : P ≠ 0)
    (small : ‖affineCoords W P false‖ ≤ 1)
    (b c v : K) (h : ‖b‖ ≤ 1)
    (zero : Q = 0 → ‖c‖ ≤ 1 ∧ v = b+c)
    (near : Q ≠ 0 → 1 < ‖affineCoords W Q false‖ ∧
      ‖c - affineCoords W Q true / affineCoords W Q false‖ ≤ 1 ∧
      v = b+c-curveBoxSlope W P Q) :
    ‖affineCoords W (P+Q) false‖ ≤ 1 ∧ ‖2*affineCoords W (P+Q) true‖ ≤ 1 ∧
      ‖v‖ ≤ 1 := by
  have two : ‖(2 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have scale (y : K) (hy : ‖y‖ ≤ 1) : ‖2*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) two).trans hy
  by_cases hq : Q = 0
  · obtain ⟨hc,hv⟩ := zero hq
    rw [hq,add_zero,hv]
    refine ⟨small,scale _ (curveBoxShiftY ha hb small ?_),
      (norm_add_le_max _ _).trans (max_le h hc)⟩
    have H := affineCoords_curve W P hp
    simp [affineLinear,affineCubic,h₁,h₂,h₃] at H
    linear_combination H
  obtain ⟨big,hc,hv⟩ := near hq
  have ne : P ≠ Q := fun e => (small.trans_lt big).ne (by rw [e])
  have op : P ≠ -Q := by
    intro e
    apply (small.trans_lt big).ne
    rw [e]
    cases Q <;> rfl
  obtain ⟨x,y,z⟩ := curveBoxShiftPointBound W h₁ h₂ h₃ ha hb P Q hp hq ne op small big b c h hc
  exact ⟨x,scale _ y,hv.symm ▸ z⟩

end Q484.JointCrystal
