import Mathlib

namespace Q484.Crystal
open HahnSeries

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_parameter_order_series (V : WeierstrassCurve L) (x y : LaurentSeries L)
    (src : y^2 + algebraMap L (LaurentSeries L) V.a₁*x*y + algebraMap L (LaurentSeries L) V.a₃*y =
      x^3 + algebraMap L (LaurentSeries L) V.a₂*x^2 + algebraMap L (LaurentSeries L) V.a₄*x +
        algebraMap L (LaurentSeries L) V.a₆)
    (hx : x.order < 0) (ht : (-x / y).order = 1) :
    x.order = -2 ∧ y.order = -3 := by
  have nx : x ≠ 0 := by intro e; rw [e,order_zero] at hx; omega
  have ny : y ≠ 0 := by intro e; rw [e,div_zero,order_zero] at ht; omega
  have diff := order_mul (div_ne_zero (neg_ne_zero.mpr nx) ny) ny
  rw [div_mul_cancel₀ _ ny, order_neg, ht] at diff
  have oy : (y^2).order = 2 * y.order := by rw [order_pow, nsmul_eq_mul]; norm_num
  have ox : (x^3).order = 3 * x.order := by rw [order_pow, nsmul_eq_mul]; norm_num
  have ox2 : (x^2).order = 2 * x.order := by rw [order_pow, nsmul_eq_mul]; norm_num
  have oc (i : ℤ) (hi : i ≤ (y^2).order) (hj : i ≤ (x^3).order) :
      (y^2).coeff i = (x^3).coeff i := by
    have hxy : (x*y).coeff i = 0 := coeff_eq_zero_of_lt_order (by rw [order_mul nx ny]; omega)
    have hyy : y.coeff i = 0 := coeff_eq_zero_of_lt_order (by omega)
    have hxx : x.coeff i = 0 := coeff_eq_zero_of_lt_order (by omega)
    have hxx2 : (x^2).coeff i = 0 := coeff_eq_zero_of_lt_order (by omega)
    have hn : i ≠ 0 := by omega
    rw [mul_assoc (algebraMap L (LaurentSeries L) V.a₁)] at src
    have h := congrArg (fun w : LaurentSeries L => w.coeff i) src
    simpa only [coeff_add, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      coeff_single_mul, sub_zero, coeff_single_of_ne hn, hxy, hyy, hxx, hxx2,
      mul_zero, add_zero] using h
  have he : (y^2).order = (x^3).order := by
    rcases le_total (y^2).order (x^3).order with h|h
    · exact le_antisymm h (order_le_of_coeff_ne_zero
        ((oc _ le_rfl h).symm.trans_ne (coeff_order_eq_zero.not.mpr (pow_ne_zero _ ny))))
    · exact le_antisymm (order_le_of_coeff_ne_zero
        ((oc _ h le_rfl).trans_ne (coeff_order_eq_zero.not.mpr (pow_ne_zero _ nx)))) h
  omega

theorem trace_parameter_order (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L)
    (x y : U)
    (src : y^2 + algebraMap L U V.a₁*x*y + algebraMap L U V.a₃*y =
      x^3 + algebraMap L U V.a₂*x^2 + algebraMap L U V.a₄*x + algebraMap L U V.a₆)
    (hx : (f x).order < 0) (ht : (-f x / f y).order = 1) :
    (f x).order = -2 ∧ (f y).order = -3 := by
  apply trace_parameter_order_series V _ _ _ hx ht
  simpa only [map_add, map_mul, map_pow, f.commutes] using congrArg f src

end Q484.Crystal
