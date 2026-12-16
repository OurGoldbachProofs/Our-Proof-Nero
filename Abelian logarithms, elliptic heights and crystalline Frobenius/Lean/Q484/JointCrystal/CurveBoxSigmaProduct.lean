import Q484.JointCrystal.CurveBoxSigmaLog
import Q484.HeightGrid.HSection

namespace Q484.JointCrystal
open PowerSeries Q484.Signed Q484.HeightGrid
variable {K : Type*} [NormedField K] [CharZero K]
set_option maxHeartbeats 2500000

theorem curveBoxSigmaProduct {U A B Z : PowerSeries K} (t : K)
    (hu : constantCoeff U = 1) (ha : constantCoeff A = -1)
    (hb : constantCoeff B = 1) (hz : constantCoeff Z ≠ 0)
    (h : A + U = X*U*(derivative Z*Z⁻¹-derivative B*B⁻¹-
      C (constantCoeff (derivative Z)/constantCoeff Z))) :
    hSection U A (t - constantCoeff (derivative Z)/constantCoeff Z) * C (constantCoeff Z) * B =
      U * Z * hExpSeries (C (-t)*X) := by
  let H := hSection U A (t - constantCoeff (derivative Z)/constantCoeff Z)
  let E := hExpSeries (C (-t)*X)
  have hE : derivative E = E * (-C t) := by
    unfold E
    rw [hExpSeries_derivative (by simp : constantCoeff (C (-t)*X) = 0)]
    simp [Derivation.leibniz,smul_eq_mul,E]
  have ez : constantCoeff E = 1 := hExpSeries_constant (by simp)
  have hH : U * derivative H =
      (derivative U+U*(derivative Z*Z⁻¹-derivative B*B⁻¹-C t))*H := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
    unfold H
    rw [← mul_assoc,hSection_deriv _ hu ha,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      derivative_X,map_sub]
    linear_combination hSection U A (t - constantCoeff (derivative Z)/constantCoeff Z) * h
  have hB := PowerSeries.inv_mul_cancel B (hb.symm ▸ one_ne_zero : constantCoeff B ≠ 0)
  have hZ := PowerSeries.inv_mul_cancel Z hz

  apply mul_right_cancel₀ (show C ((constantCoeff Z)⁻¹) ≠ 0 by
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (inv_ne_zero hz))
  change H * C (constantCoeff Z) * B * C ((constantCoeff Z)⁻¹) =
    U * Z * E * C ((constantCoeff Z)⁻¹)
  apply curveBoxSeriesIdentity
  · simp [H,hSection_zero,hb,hz]
  · simp [hu,ez,hz]
  · simp only [Derivation.leibniz,smul_eq_mul,derivative_C,hE]
    linear_combination (C (constantCoeff Z) * C ((constantCoeff Z)⁻¹)^2 * E) *
      (B*Z*hH + H*U*B*derivative Z*hZ - H*U*Z*derivative B*hB)

end Q484.JointCrystal
