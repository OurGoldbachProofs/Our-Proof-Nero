import Mathlib

namespace Q484.Crystal
open HahnSeries
variable {L U : Type*} [Field L] [CommRing U] [Algebra L U]

private theorem trace_scalar_coeff (a : L) (w : LaurentSeries L) (n : ℤ) :
    (algebraMap L (LaurentSeries L) a * w).coeff n = a * w.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul, sub_zero]

private theorem trace_constant_coeff (a : L) (n : ℤ) (hn : n ≠ 0) :
    (algebraMap L (LaurentSeries L) a).coeff n = 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact coeff_single_of_ne (by omega)

theorem trace_quadratic_basis (f : U →ₐ[L] LaurentSeries L) (x y : U)
    (hx : (f x).order = -2) (hy : (f y).order = -3) (A B C D E F : L)
    (h : algebraMap L U A*x^3 + algebraMap L U B*x^2 + algebraMap L U C*x +
      algebraMap L U D + algebraMap L U E*x*y + algebraMap L U F*y = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have nx : f x ≠ 0 := by intro e; rw [e, order_zero] at hx; norm_num at hx
  have ny : f y ≠ 0 := by intro e; rw [e, order_zero] at hy; norm_num at hy
  have h4 : (f x ^ 2).order = -4 := by rw [sq, order_mul nx nx, hx]; rfl
  have h5 : (f x * f y).order = -5 := by rw [order_mul nx ny, hx, hy]; rfl
  have h6 : (f x ^ 3).order = -6 := by
    rw [pow_succ, order_mul (pow_ne_zero 2 nx) nx, h4, hx]; rfl
  have g := congrArg f h
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero,
    mul_assoc (algebraMap L (LaurentSeries L) E)] at g
  have zA : A = 0 := by
    have e := congrArg (fun w : LaurentSeries L => w.coeff (-6)) g
    have nz : (f x ^ 3).coeff (-6) ≠ 0 := by
      rw [← h6]
      exact coeff_order_eq_zero.not.mpr (pow_ne_zero 3 nx)
    have c5 : (f x * f y).coeff (-6) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [h5]; decide)
    have c4 : (f x ^ 2).coeff (-6) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [h4]; decide)
    have c3 : (f y).coeff (-6) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hy]; decide)
    have c2 : (f x).coeff (-6) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hx]; decide)
    simp only [coeff_add, coeff_zero, trace_scalar_coeff,
      trace_constant_coeff D (-6) (by decide), c5, c4, c3, c2, mul_zero, zero_add, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  simp only [zA, map_zero, zero_mul, add_zero, zero_add] at g
  have zE : E = 0 := by
    have e := congrArg (fun w : LaurentSeries L => w.coeff (-5)) g
    have nz : (f x * f y).coeff (-5) ≠ 0 := by
      rw [← h5]
      exact coeff_order_eq_zero.not.mpr (mul_ne_zero nx ny)
    have c4 : (f x ^ 2).coeff (-5) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [h4]; decide)
    have c3 : (f y).coeff (-5) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hy]; decide)
    have c2 : (f x).coeff (-5) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hx]; decide)
    simp only [coeff_add, coeff_zero, trace_scalar_coeff,
      trace_constant_coeff D (-5) (by decide), c4, c3, c2, mul_zero, zero_add, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  simp only [zE, map_zero, zero_mul, add_zero, zero_add] at g
  have zB : B = 0 := by
    have e := congrArg (fun w : LaurentSeries L => w.coeff (-4)) g
    have nz : (f x ^ 2).coeff (-4) ≠ 0 := by
      rw [← h4]
      exact coeff_order_eq_zero.not.mpr (pow_ne_zero 2 nx)
    have c3 : (f y).coeff (-4) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hy]; decide)
    have c2 : (f x).coeff (-4) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hx]; decide)
    simp only [coeff_add, coeff_zero, trace_scalar_coeff,
      trace_constant_coeff D (-4) (by decide), c3, c2, mul_zero, zero_add, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  simp only [zB, map_zero, zero_mul, add_zero, zero_add] at g
  have zF : F = 0 := by
    have e := congrArg (fun w : LaurentSeries L => w.coeff (-3)) g
    have nz : (f y).coeff (-3) ≠ 0 := by
      rw [← hy]
      exact coeff_order_eq_zero.not.mpr (ny)
    have c2 : (f x).coeff (-3) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [hx]; decide)
    simp only [coeff_add, coeff_zero, trace_scalar_coeff,
      trace_constant_coeff D (-3) (by decide), c2, mul_zero, zero_add, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  simp only [zF, map_zero, zero_mul, add_zero, zero_add] at g
  have zC : C = 0 := by
    have e := congrArg (fun w : LaurentSeries L => w.coeff (-2)) g
    have nz : (f x).coeff (-2) ≠ 0 := by
      rw [← hx]
      exact coeff_order_eq_zero.not.mpr (nx)
    simp only [coeff_add, coeff_zero, trace_scalar_coeff,
      trace_constant_coeff D (-2) (by decide), mul_zero, zero_add, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  simp only [zC, map_zero, zero_mul, add_zero, zero_add] at g
  exact ⟨zA,zB,zC,(algebraMap L (LaurentSeries L)).injective (g.trans (map_zero _).symm),zE,zF⟩

end Q484.Crystal


