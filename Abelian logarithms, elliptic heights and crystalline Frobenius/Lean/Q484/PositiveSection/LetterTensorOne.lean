import Q484.PositiveSection.LetterTensorEntries

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000 in
theorem letterTensorOne (Λ T R G : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R] [Fintype G]
    [DecidableEq G] (d J : ℕ) (K : Type*) [Field K] :
    globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R =>
      (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) K))) = 1 := by
  ext ⟨a, ⟨b, x⟩, y⟩ ⟨a', ⟨b', x'⟩, y'⟩ : 1
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases h : ∀ r, (y r, x r) = (y' r, x' r)
      · have hx : x = x' := funext fun r => congrArg Prod.snd (h r)
        have hy : y = y' := funext fun r => congrArg Prod.fst (h r)
        subst x'
        subst y'
        simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply]
      · obtain ⟨r, hr⟩ := not_forall.mp h
        have hn : ¬ (x = x' ∧ y = y') := by
          rintro ⟨rfl, rfl⟩
          exact hr rfl
        have hij : (a, (b, x), y) ≠ (a, (b, x'), y') := by simpa using hn
        rw [Matrix.one_apply, if_neg hij]
        simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
          Prod.swap, globalShiftJointField_apply, if_true]
        apply Finset.prod_eq_zero (Finset.mem_univ r)
        rw [Matrix.one_apply, if_neg hr]
    · simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply,
        Matrix.one_apply, hb]
  · simp [globalBlocks, Matrix.blockDiagonal_apply, Matrix.one_apply, ha]

end Q484.PositiveSection
