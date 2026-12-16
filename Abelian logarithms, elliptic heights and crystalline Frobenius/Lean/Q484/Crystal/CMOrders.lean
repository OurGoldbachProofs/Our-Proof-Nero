import Mathlib

namespace Q484.Crystal
open Polynomial

variable {O R : Type*} [Ring O] [Ring R] [Algebra ℚ R]

/-- Clear a central integer denominator; no commutativity of the
endomorphism algebra is needed. -/
theorem cm_order_quadratic (i : O →+* R)
    (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, i x = (n : R) * y)
    (integral : ∀ x : O, ∃ a b : ℤ, x ^ 2 = (a : O) * x + (b : O))
    (y : R) : ∃ a b : ℚ, y ^ 2 = algebraMap ℚ R a * y + algebraMap ℚ R b := by
  obtain ⟨n, hn, x, hx⟩ := clear y
  obtain ⟨a, b, hab⟩ := integral x
  have he := congrArg i hab
  rw [map_pow, map_add, map_mul, map_intCast, map_intCast, hx,
    (Int.cast_commute n y).mul_pow, ← mul_assoc] at he
  have hn' : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
  refine ⟨((a : ℚ) * n) / (n : ℚ)^2, (b : ℚ) / (n : ℚ)^2, ?_⟩
  apply (IsUnit.map (algebraMap ℚ R) (isUnit_iff_ne_zero.mpr hn')).mul_left_cancel
  rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ hn',
      mul_div_cancel₀ _ hn', map_pow, map_mul, map_intCast, map_intCast, map_intCast]
  exact he

theorem cm_quadratic_polynomial
    (quad : ∀ y : R, ∃ a b : ℚ, y ^ 2 = algebraMap ℚ R a * y + algebraMap ℚ R b)
    (x : R) : ∃ p : Polynomial ℚ, p.natDegree = 2 ∧ aeval x p = 0 := by
  obtain ⟨a,b,h⟩ := quad x
  refine ⟨X ^ 2 - (C a * X + C b), ?_, ?_⟩
  · have hl : (C a * X + C b).natDegree < 2 := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (natDegree_mul_le) (by simp)
      · simp
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hl), natDegree_X_pow]
  · rw [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C, h, sub_self]

theorem cm_order_polynomial (i : O →+* R)
    (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, i x = (n : R) * y)
    (integral : ∀ x : O, ∃ a b : ℤ, x ^ 2 = (a : O) * x + (b : O)) :
    ∀ x : R, ∃ p : Polynomial ℚ, p.natDegree = 2 ∧ aeval x p = 0 :=
  cm_quadratic_polynomial (cm_order_quadratic i clear integral)

end Q484.Crystal
