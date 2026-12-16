import Q484.JointCrystal.CurveBoxSeriesIdentity
import Q484.Height.Cocycle

namespace Q484.JointCrystal
open PowerSeries Q484.Height
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [CharZero K]

theorem curveBoxHProduct {s a b l A B Z : PowerSeries K} {x y z m : K}
    (hs : s ≠ 0) (hs₀ : constantCoeff s = 0) (hl : constantCoeff l = -1)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1) (hz : constantCoeff Z = 1)
    (hxy : z = x + y - m)
    (hA : s * derivative A = (derivative s - s * C x + a) * A)
    (hB : s * derivative B = (derivative s - s * C y + b) * B)
    (hZ : s * derivative Z = (derivative s - s * C z + l) * Z)
    (hR : s * derivative (-(s * C m + l)) =
      (derivative s + a + b - s * C m - l) * (-(s * C m + l))) :
    A * B = -(s * C m + l) * Z := by
  refine curveBoxSeriesProduct (C := (derivative s - s * C x + a) +
    (derivative s - s * C y + b)) ha hb (by simp [hs₀,hl]) hz hs ?_ ?_
  · linear_combination B * hA + A * hB
  · rw [hxy, map_sub, map_add] at hZ
    linear_combination Z * hR - (s * C m + l) * hZ

theorem curveBoxCocycle_value {V : Type*} [AddCommGroup V] (h : V → K) (x y : V)
    {R : K} (hx : h x ≠ 0) (hy : h y ≠ 0) (hprod : h x * h y = R * h (x+y)) :
    poincareCocycle h x y = R⁻¹ := by
  have hr : R ≠ 0 := left_ne_zero_of_mul (hprod ▸ mul_ne_zero hx hy)
  unfold poincareCocycle
  apply (div_eq_iff (mul_ne_zero hx hy)).mpr
  rw [hprod, inv_mul_cancel_left₀ hr]

end Q484.JointCrystal
