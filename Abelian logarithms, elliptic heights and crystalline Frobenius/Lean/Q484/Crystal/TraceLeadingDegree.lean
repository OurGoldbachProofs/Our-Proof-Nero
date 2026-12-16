import Mathlib

namespace Q484.Crystal
open HahnSeries

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem degree_scalar_coeff (a : L) (x : LaurentSeries L) (n : ℤ) :
    (algebraMap L (LaurentSeries L) a * x).coeff n = a * x.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul, sub_zero]

private theorem degree_constant_coeff (a : L) (n : ℤ) (hn : n < 0) :
    (algebraMap L (LaurentSeries L) a).coeff n = 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact coeff_single_of_ne (by omega)

private theorem degree_nonzero (x : LaurentSeries L) (n : ℤ) (hn : n < 0)
    (hx : x.order = n) : x.coeff n ≠ 0 := by
  rw [← hx, ne_eq, coeff_order_eq_zero]
  intro h
  rw [h, order_zero] at hx
  omega

theorem trace_quadratic_leading (f : U →ₐ[L] LaurentSeries L) (t x : U)
    (a b c : L) (ht : (f t).order = -1) (hx : (f x).order = -2)
    (h : x = algebraMap L U a * t^2 + algebraMap L U b * t + algebraMap L U c) :
    a ≠ 0 := by
  intro ha
  apply degree_nonzero _ _ (by decide : (-2 : ℤ) < 0) hx
  have ht' : (f t).coeff (-2) = 0 := coeff_eq_zero_of_lt_order (by omega)
  rw [h, ha, map_zero, zero_mul, zero_add, map_add, map_mul, f.commutes, f.commutes,
    coeff_add, degree_scalar_coeff, ht', degree_constant_coeff _ _ (by decide), mul_zero, add_zero]

theorem trace_cubic_leading (f : U →ₐ[L] LaurentSeries L) (t y : U)
    (d e b g : L) (ht : (f t).order = -1) (hy : (f y).order = -3)
    (h : y = algebraMap L U d * t^3 + algebraMap L U e * t^2 +
      algebraMap L U b * t + algebraMap L U g) : d ≠ 0 := by
  intro hd
  apply degree_nonzero _ _ (by decide : (-3 : ℤ) < 0) hy
  have ht' : (f t).coeff (-3) = 0 := coeff_eq_zero_of_lt_order (by omega)
  have hsq : (f t ^ 2).coeff (-3) = 0 := by
    apply coeff_eq_zero_of_lt_order
    rw [order_pow, ht]
    decide
  rw [h, hd, map_zero, zero_mul, zero_add]
  simp only [map_add, map_mul, map_pow, f.commutes, coeff_add, degree_scalar_coeff,
    ht', hsq, degree_constant_coeff _ (-3) (by decide), mul_zero, add_zero]

theorem trace_order_sub_scalar (f : U →ₐ[L] LaurentSeries L) (x y : U) (l : L)
    (hx : (f x).order = -2) (hy : (f y).order = -3) :
    (f (y - algebraMap L U l * x)).order = -3 := by
  have hc (i : ℤ) (hi : i ≤ -3) :
      (f (y - algebraMap L U l * x)).coeff i = (f y).coeff i := by
    have hz : (f x).coeff i = 0 := coeff_eq_zero_of_lt_order (by omega)
    rw [map_sub, map_mul, f.commutes, coeff_sub, degree_scalar_coeff, hz, mul_zero, sub_zero]
  have nz := (hc (-3) le_rfl).trans_ne (degree_nonzero _ _ (by decide : (-3 : ℤ) < 0) hy)
  refine le_antisymm (order_le_of_coeff_ne_zero nz)
    ((le_order_iff_forall (ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [hc i hi.le]
  exact coeff_eq_zero_of_lt_order (by omega)

end Q484.Crystal
