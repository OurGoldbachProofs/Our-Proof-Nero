import Mathlib

namespace Q484.Crystal
open HahnSeries

variable {L : Type*} [Field L]

private theorem trace_coeff_scalar (a : L) (x : LaurentSeries L) (n : ℤ) :
    (algebraMap L (LaurentSeries L) a * x).coeff n = a * x.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul, sub_zero]

theorem trace_leading (W : WeierstrassCurve L) (x y : LaurentSeries L)
    (hx : x.order = -2) (hy : y.order = -3)
    (h : y^2 + algebraMap L (LaurentSeries L) W.a₁ * x * y +
        algebraMap L (LaurentSeries L) W.a₃ * y =
      x^3 + algebraMap L (LaurentSeries L) W.a₂ * x^2 +
        algebraMap L (LaurentSeries L) W.a₄ * x + algebraMap L (LaurentSeries L) W.a₆) :
    y.coeff (-3) ^ 2 = x.coeff (-2) ^ 3 := by
  have nx : x ≠ 0 := by intro e; rw [e, order_zero] at hx; norm_num at hx
  have ny : y ≠ 0 := by intro e; rw [e, order_zero] at hy; norm_num at hy
  have hxx : (x * x).order = -4 := by rw [order_mul nx nx, hx]; rfl
  have xy : (x * y).coeff (-6) = 0 := by
    apply coeff_eq_zero_of_lt_order
    rw [order_mul nx ny, hx, hy]
    decide
  have xx : (x * x).coeff (-6) = 0 :=
    coeff_eq_zero_of_lt_order (by rw [hxx]; decide)
  have x6 : x.coeff (-6) = 0 := coeff_eq_zero_of_lt_order (by rw [hx]; decide)
  have y6 : y.coeff (-6) = 0 := coeff_eq_zero_of_lt_order (by rw [hy]; decide)
  have yy := coeff_mul_order_add_order y y
  rw [leadingCoeff_eq, hy] at yy
  have x2 := coeff_mul_order_add_order x x
  rw [leadingCoeff_eq, hx] at x2
  have x3 := coeff_mul_order_add_order (x * x) x
  rw [leadingCoeff_eq, leadingCoeff_eq, hxx, hx] at x3
  change (x * x).coeff (-4) = x.coeff (-2) * x.coeff (-2) at x2
  change (x * x * x).coeff (-6) = (x * x).coeff (-4) * x.coeff (-2) at x3
  change (y * y).coeff (-6) = y.coeff (-3) * y.coeff (-3) at yy
  have const6 : (algebraMap L (LaurentSeries L) W.a₆).coeff (-6) = 0 := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact coeff_single_of_ne (by decide)
  rw [mul_assoc (algebraMap L (LaurentSeries L) W.a₁), pow_succ x 2, sq, sq] at h
  have e := congrArg (fun s : LaurentSeries L => s.coeff (-6)) h
  simpa only [coeff_add, trace_coeff_scalar, xy, xx, x6, y6, const6, yy, x3, x2,
    mul_zero, add_zero, pow_succ (x.coeff (-2)) 2, sq] using e

theorem trace_leading_add_regular (x y u v : LaurentSeries L)
    (hu : 0 ≤ u.order) (hv : 0 ≤ v.order)
    (h : y.coeff (-3) ^ 2 = x.coeff (-2) ^ 3) :
    (y + v).coeff (-3) ^ 2 = (x + u).coeff (-2) ^ 3 := by
  have h₂ : u.coeff (-2) = 0 := coeff_eq_zero_of_lt_order (by omega)
  have h₃ : v.coeff (-3) = 0 := coeff_eq_zero_of_lt_order (by omega)
  rwa [coeff_add, coeff_add, h₂, h₃, add_zero, add_zero]

end Q484.Crystal

