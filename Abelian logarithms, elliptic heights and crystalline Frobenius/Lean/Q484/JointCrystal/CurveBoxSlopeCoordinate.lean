import Q484.JointCrystal.CurveBoxSlopeAverage
import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height

theorem curveBoxSlopeCoordinate {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (N : ℕ) (hn : 0 < N) (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (R : W.Point) (hR : N • R ≠ 0) :
    ∃ b : W.Point → K, ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      affineCoords W P false ≠ affineCoords W Q false →
      b (P+Q) = b P + b Q - curveBoxSlope W P Q := by
  have hc : 0 < Nat.card (killedBy N W.Point) := by
    change 0 < Nat.card {P : W.Point // N • P = 0}
    rw [card]
    exact pow_pos hn _
  obtain ⟨b,law⟩ := curveBoxSlopeAverage N hc (curveBoxSlope W) R hR
    (curveBoxSlopeCocycle W h₁ h₂ h₃ N)
  refine ⟨b,?_⟩
  intro P Q hP hQ hp hq ne
  have aux := (trace_slope_coordinate_iff W Q P hq hp).mpr
  exact law P Q hP hQ hp hq (fun e => ne (aux (.inl e)).symm) (fun e => ne (aux (.inr e)).symm)

end Q484.JointCrystal
