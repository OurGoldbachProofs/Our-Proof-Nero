import Mathlib

namespace Q484.Spectral

open Polynomial

/- Q484_Heights_Frobenius.tex, lines 4879–4891. The coefficient b is
an arbitrary entry of the assigned block, including zero for padding. -/

theorem gaugeExponent (a y y' j : ℤ) :
    (y' - y - a)^2 =
      (-2*a*y' + j*a^2) + (y' - y)^2 - (-2*a*y + (j-1)*a^2) := by
  ring

variable {K : Type*} [Field K]

theorem gaugeEntry (x : K) (hx : x ≠ 0) (a y y' j : ℤ) (b : K) :
    x ^ ((y' - y - a)^2 : ℤ) * b =
      x ^ (-2*a*y' + j*a^2) * (x ^ ((y' - y)^2 : ℤ) * b) *
        (x ^ (-2*a*y + (j-1)*a^2))⁻¹ := by
  rw [gaugeExponent a y y' j, zpow_sub₀ hx, zpow_add₀ hx, div_eq_mul_inv]
  ring

noncomputable def gaugePolynomial (a y y' : ℤ) (b : K) : K[X] :=
  X ^ ((y' - y - a)^2).toNat * C b

theorem gaugePolynomial_eval_zero (a y y' : ℤ) (b : K) :
    (gaugePolynomial a y y' b).eval 0 = if y' - y = a then b else 0 := by
  by_cases h : y' - y = a
  · simp [gaugePolynomial, h]
  · have hs : 0 < (y' - y - a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have hn : ((y' - y - a)^2).toNat ≠ 0 := by omega
    simp [gaugePolynomial, h, zero_pow hn]

theorem gaugePolynomial_eval_ne_zero (x : K) (hx : x ≠ 0)
    (a y y' j : ℤ) (b : K) :
    (gaugePolynomial a y y' b).eval x =
      x ^ (-2*a*y' + j*a^2) * (x ^ ((y' - y)^2 : ℤ) * b) *
        (x ^ (-2*a*y + (j-1)*a^2))⁻¹ := by
  rw [gaugePolynomial, eval_mul, eval_pow, eval_X, eval_C,
    ← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg _)]
  exact gaugeEntry x hx a y y' j b

end Q484.Spectral
