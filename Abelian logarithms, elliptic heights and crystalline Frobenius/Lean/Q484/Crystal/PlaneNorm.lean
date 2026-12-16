import Mathlib

namespace Q484.Crystal
open Polynomial

variable {k : Type*} [Field k]

/-- Norm along the affine double cover y² + h y = f. -/
noncomputable def planeNorm (h f A B : k[X]) : k[X] :=
  A^2 - h*A*B - f*B^2

theorem planeNorm_eval_zero (h f A B : k[X]) (x y : k)
    (curve : y^2 + h.eval x * y = f.eval x)
    (zero : A.eval x + B.eval x * y = 0) :
    (planeNorm h f A B).eval x = 0 := by
  simp only [planeNorm, eval_sub, eval_mul, eval_pow]
  rw [← curve, eq_neg_of_add_eq_zero_left zero]
  ring

/-- The square has even degree and the cubic times a square has odd degree.
The cross term has strictly smaller degree than their maximum. -/
theorem planeNorm_ne_zero (h f A B : k[X]) (hh : h.natDegree ≤ 1)
    (hf : f.natDegree = 3) (nz : A ≠ 0 ∨ B ≠ 0) :
    planeNorm h f A B ≠ 0 := by
  by_cases hb : B = 0
  · have ha := nz.resolve_right (not_not.mpr hb)
    simp [planeNorm, hb, ha]
  have fnz : f ≠ 0 := by
    intro he
    simp [he] at hf
  have df : (f*B^2).natDegree = 3 + 2*B.natDegree := by
    rw [natDegree_mul fnz (pow_ne_zero 2 hb), hf, natDegree_pow]
  have dc : (h*A*B).natDegree ≤ 1 + A.natDegree + B.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      (natDegree_mul_le.trans (Nat.add_le_add_right hh _)) _)
  intro eq
  unfold planeNorm at eq
  have e := sub_eq_zero.mp eq
  by_cases large : 3 + 2*B.natDegree < 2*A.natDegree
  · have lt : (h*A*B).natDegree < (A^2).natDegree := by
      rw [natDegree_pow]
      omega
    have de := congrArg natDegree e
    rw [natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_pow, df] at de
    omega
  · have bound := natDegree_sub_le (A^2) (h*A*B)
    rw [e, df, natDegree_pow] at bound
    omega

end Q484.Crystal
