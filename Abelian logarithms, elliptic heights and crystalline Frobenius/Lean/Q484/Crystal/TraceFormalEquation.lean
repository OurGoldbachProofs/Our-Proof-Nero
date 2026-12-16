import Mathlib

namespace Q484.Crystal
open PowerSeries

set_option maxHeartbeats 800000 in
theorem trace_formal_equation {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (ov : (f v).order = -3)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (z : -f u / f v = algebraMap (PowerSeries L) (LaurentSeries L) X)
    (w : PowerSeries L) (hw : algebraMap (PowerSeries L) (LaurentSeries L) w = -1 / f v) :
    w = X^3 + C V.a₁*X*w + C V.a₂*X^2*w + C V.a₃*w^2 + C V.a₄*X*w^2 + C V.a₆*w^3 := by
  have nv : f v ≠ 0 := by intro h; rw [h, HahnSeries.order_zero] at ov; omega
  have h := congrArg f src
  simp only [map_add, map_mul, map_pow, f.commutes] at h
  have hc (a : L) : algebraMap (PowerSeries L) (LaurentSeries L) (C a) =
      algebraMap L (LaurentSeries L) a := by
    change ((C a : PowerSeries L) : LaurentSeries L) = _
    ext i
    rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C, hi, Ne.symm hi]
  apply IsFractionRing.injective (PowerSeries L) (LaurentSeries L)
  simp only [map_add, map_mul, map_pow, hc, hw, ← z]
  apply mul_right_cancel₀ (pow_ne_zero 3 nv)
  linear_combination (norm := (field_simp; ring)) -h

end Q484.Crystal
