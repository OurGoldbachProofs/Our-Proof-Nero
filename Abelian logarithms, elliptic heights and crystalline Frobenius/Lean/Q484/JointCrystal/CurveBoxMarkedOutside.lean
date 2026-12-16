import Q484.JointCrystal.CurveBoxShortEvaluate
import Q484.Crystal.AffineChart
import Q484.JointCrystal.CurveBoxShortPoint

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 1800000

theorem markedOutside {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {v : PowerSeries K} (d : SigmaFormalChart W v) {N : ℕ}
    (D : CurveBoxShort K (killedBy N W.Point))
    (hx : D.x = fun u => affineCoords W u.val false)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t)
    (hY : D.Y₀*d.w = X^3)
    {u : K} (hu : D.B*‖u‖ < 1) (hu₀ : u ≠ 0) (Q : W.Point) (hq : Q ≠ 0)
    (hqx : affineCoords W Q false = hValue d.t u / hValue d.w u) :
    N • Q ≠ 0 := by
  intro e
  let z : killedBy N W.Point := ⟨Q,e⟩
  have he : z ≠ 0 := fun h => hq (congrArg Subtype.val h)
  have h := (D.shortPoint hu₀ hu).2.2 z he
  apply h
  rw [(D.shortEvaluate d ht hX hY hu).1,inv_div,hx]
  exact hqx.symm

end Q484.JointCrystal.CurveBoxShort
