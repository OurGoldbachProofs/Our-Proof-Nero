import Q484.Smooth.ShiftLetters

namespace Q484.Smooth

open Matrix

variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y]

theorem tensorCyclicShift_transpose (N : ℕ) [NeZero N] (u : R → ℤ) :
    (tensorCyclicShift N u)ᵀ = tensorCyclicShift N (-u) := by
  ext i j : 1
  have h : shiftLetters N u j = i ↔ shiftLetters N (-u) i = j := by
    rw [← shiftLetters_symm]
    exact (shiftLetters N u).eq_symm_apply.symm.trans eq_comm
  simp only [Matrix.transpose_apply, tensorCyclicShift_letters, h]

theorem tensorColumn_rank (N : ℕ) [NeZero N] (u : R → ℤ)
    (X : (R → ℤ) → Y → ℂ) (E : Matrix Y Y ℂ)
    (h : ∀ x, E *ᵥ X x = X (x - u)) :
    let A := Matrix.of fun y (i : R → Fin N) => X (fun r => ((i r).val : ℤ)) y
    (E * A - A * tensorCyclicShift N u).rank * N ≤
      Fintype.card (R → Fin N) * ∑ r, (u r).natAbs := by
  intro A
  have he : (E * A)ᵀ = Matrix.of fun (i : R → Fin N) y =>
      X (fun r => (i r).val + (-u) r) y := by
    ext i y : 1
    change (E *ᵥ X (fun r => ((i r).val : ℤ))) y = _
    rw [h, sub_eq_add_neg]
    rfl
  rw [← Matrix.rank_transpose, Matrix.transpose_sub, Matrix.transpose_mul A,
    tensorCyclicShift_transpose, he]
  have ht := tensorShiftBoundary_rank (N := N) (-u) X
  simp only [Pi.neg_apply, Int.natAbs_neg] at ht
  exact ht

end Q484.Smooth
