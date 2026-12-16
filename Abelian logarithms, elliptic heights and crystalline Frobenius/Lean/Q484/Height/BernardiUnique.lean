import Q484.Signed.SigmaBernardi
import Q484.Signed.SigmaODE

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [Field K] [CharZero K]

/-- The formal logarithmic derivative is constant, and both integration
constants are fixed by the zeroth and first coefficients. -/
theorem bernardi_unit_unique {w : PowerSeries K}
    (hw : constantCoeff w = 1) (hd : constantCoeff (derivative w) = 0)
    (h : derivative (derivative w * w⁻¹) = 0) : w = 1 := by
  have hlog : derivative w * w⁻¹ = 0 := by
    apply PowerSeries.derivative.ext
    · rw [h, map_zero]
    · simp [hd]
  have hn : constantCoeff w ≠ 0 := by rw [hw]; exact one_ne_zero
  apply PowerSeries.derivative.ext
  · have he := congrArg (fun t : PowerSeries K => t * w) hlog
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel w hn, mul_one, zero_mul,
      show derivative (1 : PowerSeries K) = 0 by simp] using he
  · simp [hw]

/-- The normalized quotient may be given after clearing a common pole.
This version avoids dividing by either vanishing sigma factor. -/
theorem bernardi_ratio_unique {F G w D U : PowerSeries K}
    (hD : D ≠ 0) (hG : G ≠ 0) (ratio : F = w * G)
    (hw : constantCoeff w = 1) (hd : constantCoeff (derivative w) = 0)
    (hf : D * sigmaCurv F = U * F^2)
    (hg : D * sigmaCurv G = U * G^2) : F = G := by
  rw [ratio, sigmaCurv_mul] at hf
  have h : sigmaCurv w = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hD (pow_ne_zero 2 hG))
    linear_combination hf - w^2 * hg
  have he : w = 1 := by
    apply sigma_ode_unique (c := 0) hw hd
    · simpa [sigmaCurv] using h
    · simp
    · simp
  rw [ratio, he, one_mul]

end Q484.Height