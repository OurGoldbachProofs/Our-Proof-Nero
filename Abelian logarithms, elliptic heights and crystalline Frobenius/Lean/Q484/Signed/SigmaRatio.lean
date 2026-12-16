import Mathlib

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

noncomputable def sigmaCurv (w : PowerSeries K) : PowerSeries K :=
  derivative (derivative w) * w - (derivative w)^2

theorem sigmaCurv_mul (w B : PowerSeries K) :
    sigmaCurv (w * B) = sigmaCurv w * B^2 + sigmaCurv B * w^2 := by
  simp only [sigmaCurv, Derivation.leibniz, smul_eq_mul, map_add]
  ring

theorem sigmaCurv_ratio {A B w T u v : PowerSeries K} {c : K}
    (hw : w * B = A) (hb : B ≠ 0) (ht : T ≠ 0)
    (ha : T * sigmaCurv A = u * A^2) (hd : T * sigmaCurv B = v * B^2)
    (he : u - v = T * C c) : sigmaCurv w = C c * w^2 := by
  rw [← hw, sigmaCurv_mul] at ha
  apply mul_left_cancel₀ ht
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  linear_combination ha - w^2 * hd + (w^2 * B^2) * he

end Q484.Signed
