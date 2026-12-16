import Mathlib

namespace Q484.Crystal
open Polynomial

/-- A nonscalar endomorphism satisfying a quadratic relation has irreducible
quadratic minimal polynomial, also in a noncommutative division algebra. -/
theorem end_minpoly_quadratic {R : Type*} [DivisionRing R] [Algebra ℚ R]
    (x : R) (p : ℚ[X]) (hp : p.natDegree = 2) (he : aeval x p = 0)
    (hx : ∀ q : ℚ, x ≠ algebraMap ℚ R q) :
    Irreducible (minpoly ℚ x) ∧ (minpoly ℚ x).natDegree = 2 := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hi : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨p,hn,he⟩).isIntegral
  refine ⟨minpoly.irreducible hi, ?_⟩
  have hle := natDegree_le_of_dvd (minpoly.dvd ℚ x he) hn
  have hpos := minpoly.natDegree_pos hi
  by_contra h
  have hd : (minpoly ℚ x).natDegree = 1 := by omega
  have eq : minpoly ℚ x = X + C ((minpoly ℚ x).coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 =>
      have hc := (minpoly.monic hi).coeff_natDegree
      rw [hd] at hc
      simp [hc]
    | n+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X, coeff_C]
  have ev := minpoly.aeval ℚ x
  rw [eq, map_add, aeval_X, aeval_C] at ev
  apply hx (-((minpoly ℚ x).coeff 0))
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left ev

end Q484.Crystal
