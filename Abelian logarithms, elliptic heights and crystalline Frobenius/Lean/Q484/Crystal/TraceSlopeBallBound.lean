import Q484.Crystal.TraceSlopeBallPoint
import Q484.Crystal.TraceSlopeBallChord
import Q484.Crystal.TraceSlopeBadSection

namespace Q484.Crystal
open WeierstrassCurve.Affine

theorem trace_slope_ball_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (N : ℕ) (positive : 0 < N)
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (b : W.Point → K)
    (add : ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      affineCoords W P false ≠ affineCoords W Q false →
      b (P+Q) = b P + b Q - (affineCoords W P true - affineCoords W Q true) /
        (affineCoords W P false - affineCoords W Q false))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0) :
    ‖affineCoords W T false‖ ≤ 1 / ‖(N : K)‖^2 ∧ ‖b T‖ ≤ 1 / ‖(N : K)‖^2 := by
  classical
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have bound (P : W.Point) (hp : N • P = 0) (ne : P ≠ 0) :=
    trace_slope_ball_point W h₁ h₂ h₃ ha hb P ne N hp hn
      (IsUltrametricDist.norm_natCast_le_one K N)
  refine ⟨bound T hT nz,?_⟩
  simpa only [Real.sqrt_one] using
    trace_slope_bad_section N positive hn card (fun P => affineCoords W P false)
      b 1 zero_le_one bound (trace_slope_ball_chord W h₁ h₂ N b add) T hT nz

end Q484.Crystal

