import Q484.TraceNext.LiftInverse

namespace Q484.TraceNext

/-- Move the rank term back to the original basis, leaving the norm error there. -/
theorem splitSingle {I : Type} [Fintype I] [DecidableEq I]
    (U V Z M L E : Matrix I I ℂ) {κ ε : ℝ} (hinv : U * V = 1)
    (hsplit : V * (Z + E) * U = M + L)
    (hrank : (L.rank:ℝ) ≤ κ * Fintype.card I) (herr : ∀ p q, ‖E p q‖ ≤ ε) :
    ∃ A B : Matrix I I ℂ, Z - U * M * V = A + B ∧
      (A.rank:ℝ) ≤ κ * Fintype.card I ∧ ∀ p q, ‖B p q‖ ≤ ε := by
  refine ⟨U * L * V,-E,?_,?_,fun p q => by simpa using herr p q⟩
  · have h := congrArg (fun N => U * N * V) hsplit
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hinv, Matrix.one_mul,
      Matrix.mul_assoc (Z + E), hinv, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul] at h
    calc
      _ = Z + E - U * M * V - E := by abel
      _ = _ := by rw [h]; abel
  · exact (Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _))).trans hrank

#print axioms splitSingle
end Q484.TraceNext
