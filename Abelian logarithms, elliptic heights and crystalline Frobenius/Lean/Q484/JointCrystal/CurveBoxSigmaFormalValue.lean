import Q484.JointCrystal.CurveBoxSigmaFormal
import Q484.JointCrystal.CurveBoxExpLinear
import Q484.Signed.SigmaPointValue

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.Signed Q484.HeightGrid NormedSpace
open scoped ENNReal
variable {K V : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] [AddCommGroup V]
set_option maxHeartbeats 3600000

theorem shiftSigmaFormalValue (D : CurveBoxShort K V) (x y t : K)
    (B Z v r offset : PowerSeries K)
    (he : y^2 = 4*x^3 - D.g₂*x - D.g₃) (hv : D.X₀ = 1 + X^2*v)
    (hb : constantCoeff B = 1) (hdb : constantCoeff (derivative B) = 0)
    (hz : constantCoeff Z ≠ 0)
    (hc : sigmaCurv B = -(v+offset)*B^2) (hd : sigmaCurv Z = -(r+offset)*Z^2)
    (ch : (hParameter D.X₀ D.Y₀)^2*r*X^2 =
      (D.shiftA x y)^2*X^2 - (hParameter D.X₀ D.Y₀)^2*(C x*X^2+D.X₀))
    {q g s b z : K} (hexp : ‖-t*q‖ₑ < (expSeries K K).radius)
    (hH : SeriesValue q (D.shiftH x y (t - constantCoeff (derivative Z)/constantCoeff Z)) g)
    (hs : SeriesValue q (hParameter D.X₀ D.Y₀) s)
    (hB : SeriesValue q (X*B) b) (hZ : SeriesValue q Z z) :
    g * constantCoeff Z * b = s * z * NormedSpace.exp (-t*q) := by
  apply ((hH.mul (SeriesValue.const q (constantCoeff Z))).mul hB).unique_of_eq
    ((hs.mul hZ).mul (curveBoxExpLinear t q hexp))
  have h := D.shiftSigmaFormal x y t B Z v r offset he hv hb hdb hz hc hd ch
  unfold hParameter
  linear_combination X * h

end Q484.JointCrystal.CurveBoxShort
