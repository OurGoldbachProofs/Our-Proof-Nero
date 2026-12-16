import Q484.Crystal.AffineChart

namespace Q484.Crystal
open WeierstrassCurve.Affine

theorem trace_slope_ball_sum {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (P Q : W.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ -Q) :
    let x := affineCoords W P false
    let y := affineCoords W P true
    let u := affineCoords W Q false
    let v := affineCoords W Q true
    let s := W.slope x u y v
    affineCoords W (P+Q) false = W.addX x u s ∧
      affineCoords W (P+Q) true = W.addY x u y s := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      have hn : ¬ (x = u ∧ y = W.negY u v) := by
        intro e
        apply hne
        rw [Point.neg_some, Point.some.injEq]
        exact e
      rw [Point.add_some hn]
      exact ⟨rfl,rfl⟩

end Q484.Crystal
