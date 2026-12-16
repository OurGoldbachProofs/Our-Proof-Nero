import Mathlib

namespace Q484.JointCrystal
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

theorem curveBoxSeriesIdentity {A B : PowerSeries K}
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (h : derivative A * B = A * derivative B) : A = B := by
  have hn : constantCoeff B ≠ 0 := by rw [hb]; exact one_ne_zero
  have he : A * B⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_inv',
        PowerSeries.derivative_one]
      linear_combination (B⁻¹)^2 * h - (derivative A * B⁻¹) * (PowerSeries.mul_inv_cancel B hn)
    · simp [ha, hb, PowerSeries.constantCoeff_inv]
  have eq := congrArg (fun t : PowerSeries K => t * B) he
  simpa only [mul_assoc, PowerSeries.inv_mul_cancel B hn, mul_one, one_mul] using eq

theorem curveBoxSeriesFraction {A B C D : PowerSeries K}
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1) (hd : D ≠ 0)
    (hA : D * derivative A = A * C) (hB : D * derivative B = B * C) : A = B := by
  apply curveBoxSeriesIdentity ha hb
  apply mul_left_cancel₀ hd
  linear_combination B * hA - A * hB

theorem curveBoxSeriesProduct {A B H L C D : PowerSeries K}
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (hh : constantCoeff H = 1) (hl : constantCoeff L = 1) (hd : D ≠ 0)
    (hA : D * (derivative A * B + A * derivative B) = A * B * C)
    (hH : D * (derivative H * L + H * derivative L) = H * L * C) :
    A * B = H * L := by
  refine curveBoxSeriesFraction (C := C) (by simp [ha,hb]) (by simp [hh,hl]) hd ?_ ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination hA
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination hH

end Q484.JointCrystal
