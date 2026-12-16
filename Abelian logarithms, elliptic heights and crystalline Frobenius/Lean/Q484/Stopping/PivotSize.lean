import Q484.Stopping.Minor

namespace Q484.Stopping

/-- Each entry of the numerator in the pivot coordinates is a determinant
with a single column replaced, so it has the original minor bound. -/
theorem stopping_pivot_size {n : ℕ} {J : Type*}
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) J ℤ) (R : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ R) (hB : ∀ i j, (B i j).natAbs ≤ R)
    (i : Fin n) (j : J) :
    ((A.adjugate * B) i j).natAbs ≤ n.factorial * R ^ n := by
  change (A.adjugate.mulVec (fun k => B k j) i).natAbs ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  apply stopping_minor_size
  intro a b
  by_cases h : b = i
  · subst b
    simpa using hB a j
  · simpa [Matrix.updateCol_ne h] using hA a b

end Q484.Stopping
