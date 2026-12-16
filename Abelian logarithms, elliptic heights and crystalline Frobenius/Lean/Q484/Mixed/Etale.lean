import Mathlib

namespace Q484.Mixed

open Polynomial IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Section 5.1. A chosen root contributes at most the degree of its equation. -/
theorem adjoin_nthRoot_degree {N : ℕ} (hN : 0 < N) {a : K} {x : L}
    (hx : x ^ N = algebraMap K L a) :
    FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) ∧
    Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) ≤ N := by
  have hm : (X ^ N - C a).Monic := monic_X_pow_sub_C a hN.ne'
  have he : aeval x (X ^ N - C a) = 0 := by simp [hx]
  have hi : IsIntegral K x := ⟨_, hm, he⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hi, ?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  simpa only [natDegree_X_pow_sub_C] using
    (natDegree_le_of_dvd (minpoly.dvd K x he) hm.ne_zero)

/-- Section 5.1, line 1349. The base can already contain the torsion field.
No separability or independence of the chosen roots is required. -/
theorem adjoin_nthRoots_degree {t N : ℕ} (hN : 0 < N)
    (a : Fin t → K) (x : Fin t → L) (hx : ∀ i, x i ^ N = algebraMap K L (a i)) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) ∧
    Module.finrank K (IntermediateField.adjoin K (Set.range x)) ≤ N ^ t := by
  classical
  have bound (s : Finset (Fin t)) :
      FiniteDimensional K (IntermediateField.adjoin K (x '' (s : Set (Fin t)))) ∧
      Module.finrank K (IntermediateField.adjoin K (x '' (s : Set (Fin t)))) ≤ N ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
      exact ⟨(IntermediateField.botEquiv K L).symm.toLinearEquiv.finiteDimensional, le_rfl⟩
    | @insert i s his ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union, Finset.card_insert_of_notMem his, pow_succ']
      obtain ⟨hi, di⟩ := adjoin_nthRoot_degree hN (hx i)
      obtain ⟨hs, ds⟩ := ih
      exact ⟨IntermediateField.finiteDimensional_sup _ _,
        (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul di ds)⟩
  have hr : x '' (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)) = Set.range x := by
    ext y
    simp
  have hu := bound Finset.univ
  rw [hr, Finset.card_univ, Fintype.card_fin] at hu
  exact hu

/-- The local calculation at every allowed prime, valid in particular over
the integral closure of a discrete valuation ring. -/
theorem nthRoot_derivative_unit {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (hNu : IsUnit (N : R)) {a x : R} (ha : IsUnit a) (hx : x ^ N = a) :
    IsUnit ((derivative (X ^ N - C a)).eval x) := by
  have hu : IsUnit (x * x ^ (N - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hN, hx]
    exact ha
  have hxu : IsUnit x := isUnit_of_mul_isUnit_left hu
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C,
    eval_pow, eval_X]
  exact hNu.mul (hxu.pow _)

end Q484.Mixed
