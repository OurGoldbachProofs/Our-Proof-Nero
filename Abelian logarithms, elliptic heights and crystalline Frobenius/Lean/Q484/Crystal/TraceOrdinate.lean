import Mathlib

namespace Q484.Crystal
open HahnSeries

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem ordinate_scalar_coeff (a : L) (x : LaurentSeries L) (n : ℤ) :
    (algebraMap L (LaurentSeries L) a * x).coeff n = a * x.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul, sub_zero]

theorem trace_ordinate_series (W : WeierstrassCurve L) (r s : LaurentSeries L)
    (hr : 0 ≤ r.order)
    (h : s^2 + algebraMap L (LaurentSeries L) W.a₁*r*s +
        algebraMap L (LaurentSeries L) W.a₃*s =
      r^3 + algebraMap L (LaurentSeries L) W.a₂*r^2 +
        algebraMap L (LaurentSeries L) W.a₄*r + algebraMap L (LaurentSeries L) W.a₆) :
    0 ≤ s.order := by
  by_contra! hs
  have ns : s ≠ 0 := by intro e; simp [e] at hs
  have rs : (r * s).coeff (s.order + s.order) = 0 := by
    by_cases nr : r = 0
    · simp [nr]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul nr ns]
    omega
  have rpow (n : ℕ) : (r ^ n).coeff (s.order + s.order) = 0 := by
    apply coeff_eq_zero_of_lt_order
    rw [order_pow]
    exact lt_of_lt_of_le (by omega : s.order + s.order < 0) (nsmul_nonneg hr n)
  have rc : r.coeff (s.order + s.order) = 0 := coeff_eq_zero_of_lt_order (by omega)
  have sc : s.coeff (s.order + s.order) = 0 := coeff_eq_zero_of_lt_order (by omega)
  have const : (algebraMap L (LaurentSeries L) W.a₆).coeff (s.order + s.order) = 0 := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact coeff_single_of_ne (by omega)
  rw [mul_assoc (algebraMap L (LaurentSeries L) W.a₁), sq s] at h
  have e := congrArg (fun x : LaurentSeries L => x.coeff (s.order + s.order)) h
  have ne := coeff_order_eq_zero.not.mpr ns
  apply mul_ne_zero ne ne
  simpa only [coeff_add, ordinate_scalar_coeff, rs, rpow, rc, sc, const,
    coeff_mul_order_add_order, leadingCoeff_eq, mul_zero, add_zero] using e

theorem trace_ordinate (W : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L)
    (r s : U) (hr : 0 ≤ (f r).order)
    (h : s^2 + algebraMap L U W.a₁*r*s + algebraMap L U W.a₃*s =
      r^3 + algebraMap L U W.a₂*r^2 + algebraMap L U W.a₄*r + algebraMap L U W.a₆) :
    0 ≤ (f s).order := by
  apply trace_ordinate_series W _ _ hr
  simpa only [map_add, map_mul, map_pow, f.commutes] using congrArg f h

end Q484.Crystal
