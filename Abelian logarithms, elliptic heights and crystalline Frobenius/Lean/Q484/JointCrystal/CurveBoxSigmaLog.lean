import Q484.Signed.SigmaRatio
import Q484.JointCrystal.CurveBoxSeriesIdentity

namespace Q484.JointCrystal
open PowerSeries Q484.Signed
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2200000

theorem curveBoxSigmaDLog {B v : PowerSeries K} (h : constantCoeff B ≠ 0)
    (hh : sigmaCurv B = -v * B^2) :
    derivative (derivative B * B⁻¹) = -v := by
  have he := PowerSeries.mul_inv_cancel B h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_inv']
  unfold sigmaCurv at hh
  linear_combination (B⁻¹)^2 * hh - (v*(B*B⁻¹+1)+derivative (derivative B)*B⁻¹)*he

theorem curveBoxSigmaZero {U F : PowerSeries K} (hu : constantCoeff U = 1)
    (hf : constantCoeff F = 0) (hd : constantCoeff (derivative F) = 0)
    (h : X*U*derivative F = F*derivative (X*U)) : F = 0 := by
  obtain ⟨G,hg⟩ := X_dvd_iff.mpr hf
  have un : constantCoeff U ≠ 0 := by rw [hu]; exact one_ne_zero
  have u0 : U ≠ 0 := fun e => un (by rw [e,map_zero])
  rw [hg] at hd h ⊢
  simp [Derivation.leibniz,smul_eq_mul] at hd
  have eq : derivative G * U = G * derivative U := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K)))
    rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
    linear_combination h
  have hg0 : G * U⁻¹ = 0 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_inv',map_zero]
      linear_combination (U⁻¹)^2 * eq - (derivative G * U⁻¹) * (PowerSeries.mul_inv_cancel U un)
    · simp [hd]
  have h0 := congrArg (fun x : PowerSeries K => x * U) hg0
  simp only [mul_assoc,PowerSeries.inv_mul_cancel U un,mul_one,zero_mul] at h0
  rw [h0,mul_zero]

theorem curveBoxSigmaLog {U A v r L : PowerSeries K} {x : K}
    (hu : constantCoeff U = 1) (ha : constantCoeff A = -1)
    (hU : constantCoeff (derivative U) = 0) (hA : constantCoeff (derivative A) = 0)
    (hl : constantCoeff L = 0) (hL : derivative L = v-r)
    (jet : X^2*((X*U)*derivative A - A*derivative (X*U) + A^2 - C x*(X*U)^2) =
      2*(X*U)^2*(1+X^2*v))
    (ch : (X*U)^2*r*X^2 = A^2*X^2 - (X*U)^2*(C x*X^2+(1+X^2*v))) :
    A + U = X*U*L := by
  apply sub_eq_zero.mp
  apply curveBoxSigmaZero hu
  · simp [hu,ha]
  · simp [Derivation.leibniz,smul_eq_mul,hA,hU,hl]
  apply mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K)))
  simp only [map_sub,map_add,Derivation.leibniz,derivative_X,smul_eq_mul,hL] at jet ⊢
  linear_combination jet + ch

end Q484.JointCrystal
