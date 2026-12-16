import Mathlib

namespace Q484.Curve
open Polynomial

theorem arc_minpoly {E K L : Type*} [Field E] [CharZero E] [Field K] [Field L]
    [Algebra E K] (e : K →+* L) (b : K) (hb : IsIntegral E b) :
    (minpoly E b).eval₂ (e.comp (algebraMap E K)) (e b) = 0 ∧
      (minpoly E b).derivative.eval₂ (e.comp (algebraMap E K)) (e b) ≠ 0 := by
  have h (p : E[X]) : p.eval₂ (e.comp (algebraMap E K)) (e b) = e (aeval b p) :=
    (Polynomial.hom_eval₂ p (algebraMap E K) e b).symm
  rw [h,h,minpoly.aeval,map_zero]
  exact ⟨rfl,(map_ne_zero_iff e e.injective).mpr
    ((minpoly.irreducible hb).separable.aeval_derivative_ne_zero (minpoly.aeval E b))⟩

end Q484.Curve
