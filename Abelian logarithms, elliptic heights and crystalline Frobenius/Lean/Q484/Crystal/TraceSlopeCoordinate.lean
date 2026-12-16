import Q484.Crystal.AffineChart

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
  (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0)

include hp hq

theorem trace_slope_coordinate_iff :
    affineCoords W P false = affineCoords W Q false ↔ Q = P ∨ Q = -P := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      change x = u ↔ _
      exact eq_comm.trans (Point.X_eq_iff (h₁ := g) (h₂ := h))

theorem trace_slope_coordinate (hne : Q ≠ P) (hneg : Q ≠ -P) :
    affineCoords W P false ≠ affineCoords W Q false :=
  fun e => ((trace_slope_coordinate_iff W P Q hp hq).mp e).elim hne hneg

end Q484.Crystal
