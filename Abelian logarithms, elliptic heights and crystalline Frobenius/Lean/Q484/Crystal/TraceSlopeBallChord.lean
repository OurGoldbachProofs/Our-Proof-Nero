import Q484.Crystal.TraceSlopeBallSum
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)

include h₁ h₂ in
theorem trace_slope_ball_chord (N : ℕ) (b : W.Point → K)
    (add : ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      affineCoords W P false ≠ affineCoords W Q false →
      b (P+Q) = b P + b Q - (affineCoords W P true - affineCoords W Q true) /
        (affineCoords W P false - affineCoords W Q false)) :
    ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      P ≠ Q → P ≠ -Q → (b P + b Q - b (P+Q))^2 =
        affineCoords W P false + affineCoords W Q false + affineCoords W (P+Q) false := by
  intro P Q hP hQ hp hq ne neg
  have hx := (trace_slope_coordinate W Q P hq hp ne neg).symm
  have sum := (trace_slope_ball_sum W P Q hp hq neg).1
  rw [add P Q hP hQ hp hq hx,sub_sub_cancel,sum,addX,h₁,h₂,slope_of_X_ne hx]
  ring

end Q484.Crystal
