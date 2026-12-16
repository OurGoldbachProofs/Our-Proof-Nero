import Q484.JointCrystal.CurveBoxShiftProduct
import Q484.JointCrystal.CurveBoxActualMultiplier
import Q484.JointCrystal.CurveBoxShortPoint

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries
noncomputable section
set_option maxHeartbeats 2400000

variable {K V : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V] {W : WeierstrassCurve.Affine K}
    {v : PowerSeries K} (D : CurveBoxShort K V) (d : SigmaFormalChart W v)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    {u : K} (hu : D.B*‖u‖ < 1) (hu₀ : u ≠ 0) (Q : W.Point)
    (hqx : affineCoords W Q false = hValue d.t u / hValue d.w u)
    (hqy : affineCoords W Q true = -1 / hValue d.w u)

def shiftFactor (x y m : K) : PowerSeries K :=
  -(hParameter D.X₀ D.Y₀ * C m + D.shiftA x y)

include ht hX hY hu hu₀ hqx hqy in
theorem shiftEvaluate (x₃ y₃ m : K) (hbound : ‖x₃‖ ≤ D.B ∧ ‖y₃‖ ≤ D.B)
    (hne : x₃ ≠ affineCoords W Q false) :
    hValue (D.shiftFactor x₃ y₃ m) u = -hValue d.t u *
      (m + (2 * affineCoords W Q true - y₃) / (2 * (affineCoords W Q false - x₃))) := by
  obtain ⟨eq,er,_⟩ := D.shortEvaluate d ht hX hY hu
  have ex : (hValue (hQInv D.X₀) u)⁻¹ = affineCoords W Q false := by
    rw [eq,inv_div,hqx]
  have ey : (hValue (hRInv D.Y₀) u)⁻¹ = 2 * affineCoords W Q true := by
    rw [er,inv_div,hqy,div_neg,neg_div,one_div,mul_neg,div_eq_mul_inv]
  obtain ⟨nq,nr,_⟩ := D.shortPoint hu₀ hu
  obtain ⟨hs,hq,hr⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  obtain ⟨_,_,_,ha,he⟩ := curveBoxHUnit x₃ y₃ D.hx D.hy D.hB D.h₂ D.hX D.hY hbound.1 hbound.2
  have hs' := (curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode).2.2.2.2.2
  have hf := curveBoxHFactor (s := hParameter D.X₀ D.Y₀) (m := m) (A := 1) (B := D.B)
    he hs' (by simpa using hq) (by simpa using hr) (by simpa [hParameter] using hs)
    (by simpa using ha) (zero_le_one.trans D.hB) hu nq nr (ex.trans_ne hne.symm)
  rw [ex,ey] at hf
  rw [← ht]
  exact hf

include ht hX hY hu hu₀ hqx hqy in
theorem shiftEvaluatePoint (P U : W.Point)
    (hbound : ‖affineCoords W (P+U) false‖ ≤ D.B ∧ ‖2*affineCoords W (P+U) true‖ ≤ D.B)
    (hne : affineCoords W (P+U) false ≠ affineCoords W Q false) :
    hValue (D.shiftFactor (affineCoords W (P+U) false) (2*affineCoords W (P+U) true)
      (curveBoxSlope W P U)) u = -hValue d.t u *
        (curveBoxSlope W P U + curveBoxSlope W (P+U) Q) := by
  rw [D.shiftEvaluate d ht hX hY hu hu₀ Q hqx hqy _ _ _ hbound hne,
    curveBoxSlope_comm W (P+U) Q]
  simp only [← mul_sub,mul_div_mul_left _ _ (show (2 : K) ≠ 0 by norm_num),curveBoxSlope]

end
end Q484.JointCrystal.CurveBoxShort

