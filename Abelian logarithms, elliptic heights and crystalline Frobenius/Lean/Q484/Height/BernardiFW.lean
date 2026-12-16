import Mathlib

namespace Q484.Height
open PowerSeries

/-- Fan–Wan §8.1, after (8.2), with v=t−z. Clear the four zeta
denominators before extracting the t coefficient. The coefficient ring
can itself be a ring of formal power series. -/
theorem bernardi_fw_addition {R : Type*} [CommRing R]
    (S M B D : PowerSeries R) (a a₁ a₂ b b₁ b₂ plus minus : R)
    (hS : constantCoeff S = 0) (hS' : constantCoeff (derivative S) = 1)
    (hm : constantCoeff M = -a) (hm' : constantCoeff (derivative M) = a₁)
    (hm'' : constantCoeff (derivative (derivative M)) = -a₂)
    (hb : constantCoeff B = b) (hb' : constantCoeff (derivative B) = b₁)
    (hb'' : constantCoeff (derivative (derivative B)) = b₂)
    (hd : constantCoeff D = -minus)
    (fw : S * C plus * D =
      B * C a₁ * M * C b + B * C a * derivative M * C b +
      B * C a * M * C b₁ - derivative B * C a * M * C b) :
    plus * minus = b^2 * (a₂*a-a₁^2) - a^2 * (b₂*b-b₁^2) := by
  have h := congrArg (fun F : PowerSeries R => constantCoeff (derivative F)) fw
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_mul,derivative_C,
    constantCoeff_C,map_zero,hS,hS',hm,hm',hm'',hb,hb',hb'',hd] at h
  linear_combination -h

/-- A common additive change in the x-coordinate cancels. The four
exponential factors cancel by the parallelogram identity. -/
theorem bernardi_fw_normalize {K : Type*} [Field K]
    {a a₁ a₂ b b₁ b₂ plus minus x y offset A B P M : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (ax : a₂*a-a₁^2 = -(x+offset)*a^2)
    (by' : b₂*b-b₁^2 = -(y+offset)*b^2)
    (fw : plus * minus = b^2 * (a₂*a-a₁^2) - a^2 * (b₂*b-b₁^2))
    (correction : P * M = A^2 * B^2) :
    (plus * P) * (minus * M) / ((a * A)^2 * (b * B)^2) = y - x := by
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ha hA))
    (pow_ne_zero 2 (mul_ne_zero hb hB)))).mpr
  rw [mul_mul_mul_comm plus P minus M,fw,ax,by',correction]
  ring

end Q484.Height

