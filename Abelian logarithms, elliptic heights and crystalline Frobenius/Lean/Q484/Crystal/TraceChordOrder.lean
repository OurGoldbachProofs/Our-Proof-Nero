import Q484.Crystal.Chord

namespace Q484.Crystal
open HahnSeries

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem chord_scalar_coeff (a : L) (z : LaurentSeries L) (n : ℤ) :
    (algebraMap L (LaurentSeries L) a * z).coeff n = a * z.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul, sub_zero]

set_option maxHeartbeats 800000 in
theorem trace_chord_order (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L)
    (x y : U) (u v : L) (r s : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (src : y^2 + algebraMap L U V.a₁*x*y + algebraMap L U V.a₃*y =
      x^3 + algebraMap L U V.a₂*x^2 + algebraMap L U V.a₄*x + algebraMap L U V.a₆)
    (chord : chordEquations (V.map (algebraMap L U)) x y
      (algebraMap L U u) (algebraMap L U v) r s) : 0 ≤ (f r).order := by
  have h := chord.1
  simp only [WeierstrassCurve.map] at h
  have e : r * (x*x) =
      algebraMap L U (2*u) * (r*x) + algebraMap L U (-(u^2)) * r +
      algebraMap L U u * (x*x) +
      algebraMap L U (V.a₄ - V.a₁*v + 2*V.a₂*u + u^2) * x +
      algebraMap L U (-V.a₃ - 2*v - V.a₁*u) * y +
      algebraMap L U (V.a₆ + v^2 + V.a₁*v*u - V.a₂*u^2 - u^3) := by
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    linear_combination h + src
  by_contra! hr
  have nr : f r ≠ 0 := by intro hz; rw [hz, order_zero] at hr; omega
  have nx : f x ≠ 0 := by intro hz; rw [hz, order_zero] at ox; omega
  have xx : (f x * f x).order = -4 := by rw [order_mul nx nx, ox]; rfl
  have rx : (f r * f x).order = (f r).order + -2 := by rw [order_mul nr nx, ox]
  let n := (f r).order + -4
  have neg : n < -4 := by unfold n; omega
  have zx : (f x).coeff n = 0 := coeff_eq_zero_of_lt_order (by omega)
  have zy : (f y).coeff n = 0 := coeff_eq_zero_of_lt_order (by omega)
  have zr : (f r).coeff n = 0 := coeff_eq_zero_of_lt_order (by unfold n; omega)
  have zxx : (f x * f x).coeff n = 0 := coeff_eq_zero_of_lt_order (by omega)
  have zrx : (f r * f x).coeff n = 0 := coeff_eq_zero_of_lt_order (by unfold n; omega)
  have zc (a : L) : (algebraMap L (LaurentSeries L) a).coeff n = 0 := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact coeff_single_of_ne (by omega)
  have ef := congrArg f e
  simp only [map_mul f, map_add f, f.commutes] at ef
  have eq := congrArg (fun z : LaurentSeries L => z.coeff n) ef
  simp only [coeff_add, chord_scalar_coeff, zrx, zr, zxx, zx, zy, zc, mul_zero,
    add_zero] at eq
  have on : (f r * (f x * f x)).order = n := by
    rw [order_mul nr (mul_ne_zero nx nx), xx]
  rw [← on] at eq
  exact (mul_ne_zero nr (mul_ne_zero nx nx)) (coeff_order_eq_zero.mp eq)

end Q484.Crystal
