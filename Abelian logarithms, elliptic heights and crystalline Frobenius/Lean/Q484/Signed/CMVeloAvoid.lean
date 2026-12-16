import Q484.Signed.SigmaPointDisc

namespace Q484.Signed
open WeierstrassCurve.Affine

theorem cm_velo_avoid {K A : Type*} [Field K] [DecidableEq K] [AddCommGroup A]
    {W : WeierstrassCurve.Affine K} (f : W.Point →+ A) (P : W.Point) (hp : f P ≠ 0)
    (T : f.ker) (ht : T ≠ 0) : sigmaPointX P ≠ sigmaPointX (T : W.Point) := by
  have np : P ≠ 0 := fun h => hp ((congrArg f h).trans (map_zero f))
  have nt : (T : W.Point) ≠ 0 := fun h => ht (Subtype.ext h)
  have eq : sigmaPointX P = sigmaPointX (T : W.Point) ↔
      P = (T : W.Point) ∨ P = -(T : W.Point) := by
    generalize (T : W.Point) = Q at nt ⊢
    cases P with
    | zero => exact (np rfl).elim
    | some x y h =>
      cases Q with
      | zero => exact (nt rfl).elim
      | some i j k => exact Point.X_eq_iff
  intro hx
  have zero : f (T : W.Point) = 0 := T.property
  apply hp
  rcases eq.mp hx with h | h
  · rw [h,zero]
  · rw [h,map_neg,zero,neg_zero]

end Q484.Signed
