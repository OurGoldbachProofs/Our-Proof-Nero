import Q484.JointCrystal.CurveBoxSigmaSlope
import Q484.JointCrystal.CurveBoxSigmaProduct

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.Signed Q484.HeightGrid
variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]
set_option maxHeartbeats 3600000

theorem shiftSigmaFormal (D : CurveBoxShort K V) (x y t : K)
    (B Z v r offset : PowerSeries K)
    (he : y^2 = 4*x^3 - D.g₂*x - D.g₃) (hv : D.X₀ = 1 + X^2*v)
    (hb : constantCoeff B = 1) (hdb : constantCoeff (derivative B) = 0)
    (hz : constantCoeff Z ≠ 0)
    (hc : sigmaCurv B = -(v+offset)*B^2) (hd : sigmaCurv Z = -(r+offset)*Z^2)
    (ch : (hParameter D.X₀ D.Y₀)^2*r*X^2 =
      (D.shiftA x y)^2*X^2 - (hParameter D.X₀ D.Y₀)^2*(C x*X^2+D.X₀)) :
    D.shiftH x y (t - constantCoeff (derivative Z)/constantCoeff Z) * C (constantCoeff Z) * B =
      (D.X₀ * D.Y₀⁻¹) * Z * hExpSeries (C (-t)*X) := by
  have hu : constantCoeff (D.X₀ * D.Y₀⁻¹) = 1 := by simp [D.hx,D.hy]
  have ha : constantCoeff (D.shiftA x y) = -1 := by simp [shiftA,hUnit]
  have dx : constantCoeff (derivative D.X₀) = 0 := by
    rw [hv]
    simp [pow_two,Derivation.leibniz,smul_eq_mul]
  have dy : constantCoeff (derivative D.Y₀) = 0 := by
    have h := congrArg (fun a : PowerSeries K => constantCoeff (derivative a)) D.ode
    simp [two_mul,Derivation.leibniz,smul_eq_mul,dx] at h
    linear_combination h / 2
  have du : constantCoeff (derivative (D.X₀*D.Y₀⁻¹)) = 0 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_inv']
    simp [dx,dy]
  have da : constantCoeff (derivative (D.shiftA x y)) = 0 := by
    have h := congrArg (fun a : PowerSeries K => constantCoeff (derivative a))
      (curveBoxHUnit_identity x y D.X₀ D.Y₀)
    change constantCoeff (derivative (D.shiftA x y * (1-C x*hQInv D.X₀))) =
      constantCoeff (derivative (-(1-C y*hRInv D.Y₀))) at h
    simpa [hQInv,hRInv,pow_succ,Derivation.leibniz,smul_eq_mul] using h
  apply curveBoxSigmaProduct t hu ha hb hz
  refine curveBoxSigmaLog (x := x) (v := v) (r := r) hu ha du da ?_ ?_ ?_ ?_
  · simp [hdb,div_eq_mul_inv]
  · rw [map_sub,map_sub,derivative_C,curveBoxSigmaDLog hz hd,
      curveBoxSigmaDLog (by rw [hb]; exact one_ne_zero) hc]
    ring
  · obtain ⟨nq,nr,eq,dq,dr,hs⟩ :=
      curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode
    have jet := curveBoxSigmaSlope x y D.g₂ D.g₃ _ _ _ (D.shiftA x y) he nq nr
      hQInv_zero eq dq dr hs (curveBoxHUnit_identity x y D.X₀ D.Y₀)
    have h := congrArg (fun a => a * D.X₀) jet
    rw [mul_right_comm,(hParameter_identities D.hx D.hy).2.1] at h
    rw [← mul_assoc X D.X₀]
    change _ = 2*(hParameter D.X₀ D.Y₀)^2*(1+X^2*v)
    rw [← hv]
    exact h
  · rw [← hv,← mul_assoc X D.X₀]
    exact ch

end Q484.JointCrystal.CurveBoxShort
