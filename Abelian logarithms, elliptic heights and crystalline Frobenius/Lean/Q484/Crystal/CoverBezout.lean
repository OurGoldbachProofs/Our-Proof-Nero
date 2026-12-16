import Mathlib

namespace Q484.Crystal
open Polynomial
open scoped nonZeroDivisors

/-- Clear the denominators of both Bezout coefficients. -/
theorem cover_bezout {k : Type*} [Field k]
    (g u : Polynomial (Polynomial k))
    (h : IsCoprime (g.map (algebraMap (Polynomial k) (RatFunc k)))
      (u.map (algebraMap (Polynomial k) (RatFunc k)))) :
    ∃ a b : Polynomial (Polynomial k), ∃ d : Polynomial k,
      d ≠ 0 ∧ a * g + b * u = C d := by
  obtain ⟨p, q, he⟩ := h
  obtain ⟨d, hd, hp⟩ := IsLocalization.integerNormalization_spec (Polynomial k)⁰ p
  obtain ⟨e, he', hq⟩ := IsLocalization.integerNormalization_spec (Polynomial k)⁰ q
  refine ⟨C e * IsLocalization.integerNormalization (Polynomial k)⁰ p,
    C d * IsLocalization.integerNormalization (Polynomial k)⁰ q,
    d * e, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hd)
      (mem_nonZeroDivisors_iff_ne_zero.mp he'), ?_⟩
  apply Polynomial.map_injective (algebraMap (Polynomial k) (RatFunc k))
    (IsFractionRing.injective (Polynomial k) (RatFunc k))
  have sm (a : Polynomial k) (f : Polynomial (RatFunc k)) :
      a • f = C (algebraMap (Polynomial k) (RatFunc k) a) * f := by
    calc
      a • f = (a • (1 : RatFunc k)) • f := by rw [smul_assoc, one_smul]
      _ = _ := by rw [Algebra.smul_def a (1 : RatFunc k), mul_one, Polynomial.smul_eq_C_mul]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      hp, hq, sm, sm, map_mul, map_mul]
  linear_combination
    C (algebraMap (Polynomial k) (RatFunc k) d) *
    C (algebraMap (Polynomial k) (RatFunc k) e) * he

end Q484.Crystal
