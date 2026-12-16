import Mathlib

namespace Q484.Spectral

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem factorThroughRank (C : Matrix I J ℂ) :
    ∃ (L : Matrix I (Fin C.rank) ℂ) (R : Matrix (Fin C.rank) J ℂ), L * R = C := by
  classical
  let T := C.toLin'
  let e := (Module.finBasis ℂ (LinearMap.range T)).equivFun
  let L := (LinearMap.range T).subtype.comp e.symm.toLinearMap
  let R := e.toLinearMap.comp T.rangeRestrict
  have h : L.comp R = T := by
    ext x i
    simp [L, R]
  have hm := congrArg LinearMap.toMatrix' h
  rw [LinearMap.toMatrix'_comp] at hm
  change L.toMatrix' * R.toMatrix' = C.toLin'.toMatrix' at hm
  rw [LinearMap.toMatrix'_toLin'] at hm
  exact ⟨L.toMatrix', R.toMatrix', hm⟩

/-- The two bit matrices act on the same input. -/
noncomputable def stackBits (A B : Matrix I J ℂ) : Matrix (I ⊕ I) J ℂ :=
  Matrix.of (Sum.elim A B)

theorem stackBits_rank (A B : Matrix I J ℂ) :
    (stackBits A B).rank ≤ A.rank + B.rank := by
  obtain ⟨U, V, hA⟩ := factorThroughRank A
  obtain ⟨W, X, hB⟩ := factorThroughRank B
  let L : Matrix (I ⊕ I) (Fin A.rank ⊕ Fin B.rank) ℂ :=
    Matrix.of (Sum.elim (fun i => Sum.elim (U i) (fun _ => 0))
      (fun i => Sum.elim (fun _ => 0) (W i)))
  let R : Matrix (Fin A.rank ⊕ Fin B.rank) J ℂ := Matrix.of (Sum.elim V X)
  have h : L * R = stackBits A B := by
    ext i j
    cases i with
    | inl i =>
      simpa [L, R, Matrix.mul_apply, Fintype.sum_sum_type, stackBits, Sum.elim] using
        congrArg (fun M : Matrix I J ℂ => M i j) hA
    | inr i =>
      simpa [L, R, Matrix.mul_apply, Fintype.sum_sum_type, stackBits, Sum.elim] using
        congrArg (fun M : Matrix I J ℂ => M i j) hB
  rw [← h]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)

theorem stackBits_factor (A B : Matrix I J ℂ) :
    ∃ (U W : Matrix I (Fin (stackBits A B).rank) ℂ)
      (R : Matrix (Fin (stackBits A B).rank) J ℂ), U * R = A ∧ W * R = B := by
  obtain ⟨L, R, h⟩ := factorThroughRank (stackBits A B)
  refine ⟨Matrix.of (fun i => L (.inl i)), Matrix.of (fun i => L (.inr i)), R, ?_, ?_⟩
  · ext i j
    exact congrArg (fun M : Matrix (I ⊕ I) J ℂ => M (.inl i) j) h
  · ext i j
    exact congrArg (fun M : Matrix (I ⊕ I) J ℂ => M (.inr i) j) h

end Q484.Spectral
