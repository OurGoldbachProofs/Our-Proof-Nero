import Q484.Crystal.EndMinpoly

namespace Q484.Crystal
open Polynomial

theorem cm_quadratic_degree (b c : ℤ) :
    (X ^ 2 + C (b : ℚ) * X + C (c : ℚ)).natDegree = 2 := by
  simpa only [map_one, one_mul] using
    (natDegree_quadratic (a := (1 : ℚ)) (b := (b : ℚ)) (c := (c : ℚ)) one_ne_zero)

theorem cm_quadratic_aeval {T : Type*} [Ring T] [Algebra ℚ T] (y : T) (b c : ℤ)
    (hy : y ^ 2 + (b : T) * y + (c : T) = 0) :
    aeval y (X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) = 0 := by
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C, map_intCast]
  exact hy

variable {R : Type*} [DivisionRing R] [Algebra ℚ R] (x : R) (b c : ℤ)
    (rel : x ^ 2 + (b : R) * x + (c : R) = 0)
    (hx : ∀ q : ℚ, x ≠ algebraMap ℚ R q)

include rel hx

theorem cm_quadratic_minpoly :
    minpoly ℚ x = X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
  have hm : (X ^ 2 + C (b : ℚ) * X + C (c : ℚ)).Monic := by
    rw [add_assoc]
    exact monic_X_pow_add degree_linear_lt
  have he := cm_quadratic_aeval x b c rel
  have hd := (end_minpoly_quadratic x _ (cm_quadratic_degree b c) he hx).2
  have hi : IsIntegral ℚ x := ⟨_, hm, he⟩
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly ℚ x hm he
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (minpoly.ne_zero hi),
    cm_quadratic_degree, hd]

theorem cm_quadratic_root {T : Type*} [Ring T] [Algebra ℚ T] (y : T)
    (hy : y ^ 2 + (b : T) * y + (c : T) = 0) :
    aeval y (minpoly ℚ x) = 0 := by
  rw [cm_quadratic_minpoly x b c rel hx]
  exact cm_quadratic_aeval y b c hy

end Q484.Crystal

