import Q484.JointCrystal.CurveBoxShortEvaluate
import Q484.JointCrystal.CurveBoxShortFactor
import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 2200000

theorem actualMultiplier {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {v : PowerSeries K} (d : SigmaFormalChart W v) {N : ℕ}
    (D : CurveBoxShort K (killedBy N W.Point))
    (hx : D.x = fun u => affineCoords W u.val false)
    (hy : D.y = fun u => 2*affineCoords W u.val true)
    (hm : D.m = fun u v => curveBoxSlope W u.val v.val)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    {u : K} (hu : D.B*‖u‖ < 1) (Q : W.Point)
    (hqx : affineCoords W Q false = hValue d.t u / hValue d.w u)
    (hqy : affineCoords W Q true = -1 / hValue d.w u)
    (P R : killedBy N W.Point) :
    D.multiplier u P R = (-hValue d.t u * (curveBoxSlope W P.val R.val +
      curveBoxSlope W (P.val + R.val) Q))⁻¹ := by
  obtain ⟨eq,er,_⟩ := D.shortEvaluate d ht hX hY hu
  have ex : (hValue (hQInv D.X₀) u)⁻¹ = affineCoords W Q false := by
    rw [eq,inv_div,hqx]
  have ey : (hValue (hRInv D.Y₀) u)⁻¹ = 2 * affineCoords W Q true := by
    rw [er,inv_div,hqy,div_neg,neg_div,one_div,mul_neg,div_eq_mul_inv]
  rw [multiplier,ht,hm,ex,ey,hx,hy]
  rw [curveBoxSlope_comm W (P.val + R.val) Q]
  simp only [AddSubgroup.coe_add,← mul_sub,mul_div_mul_left _ _ (show (2 : K) ≠ 0 by norm_num),
    curveBoxSlope]

end Q484.JointCrystal.CurveBoxShort
