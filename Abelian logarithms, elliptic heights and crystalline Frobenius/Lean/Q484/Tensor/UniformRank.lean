import Q484.Tensor.AssignedBlocks
import Q484.Tensor.PadMatrix

namespace Q484.Tensor
open Q484.Compression

variable {S T : Type*} [Fintype S] [Fintype T]

private theorem uniform_core_rank [DecidableEq T] (e : S ↪ T) (D : Matrix T T ℂ)
    (C : Matrix S S ℂ) (h : D.submatrix e e = C)
    (hz : ∀ y, y ∉ Set.range e → ∀ x, D y (e x) = 0) :
    D.rank ≤ C.rank + (Fintype.card T - Fintype.card S) := by
  classical
  let bad := (Finset.univ.map e)ᶜ
  have hbad : bad.card = Fintype.card T - Fintype.card S := by
    simp [bad, Finset.card_compl]
  have hp : (padMatrix e C).rank ≤ C.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hr : (D - padMatrix e C).rank ≤ bad.card := by
    apply rank_sub_le_bad_card
    intro j hj y
    have hj' : j ∈ Finset.univ.map e := by simpa [bad] using hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hj'
    by_cases hy : y ∈ Set.range e
    · obtain ⟨z,rfl⟩ := hy
      exact (congrArg (fun B : Matrix S S ℂ => B z x) h).trans
        (inclusion_conjugate_entry e C z x).symm
    · have hne (z : S) : y ≠ e z := fun he => hy ⟨z,he.symm⟩
      rw [hz y hy x]
      simp [padMatrix, Matrix.mul_apply, inclusion, hne]
  have eq : D = padMatrix e C + (D - padMatrix e C) := by abel
  exact (congrArg Matrix.rank eq).le.trans
    ((rankSumBound _ _).trans (Nat.add_le_add hp (hr.trans_eq hbad)))

theorem uniform_rank (e : S ↪ T) (L B : Matrix T T ℂ) (M A : Matrix S S ℂ)
    (hl : L.submatrix e e = M) (hb : B.submatrix e e = A)
    (hL : ∀ y, y ∉ Set.range e → ∀ x, L y (e x) = 0)
    (hB : ∀ y, y ∉ Set.range e → ∀ x, B y (e x) = 0) :
    (L - B).rank ≤ (M - A).rank + (Fintype.card T - Fintype.card S) := by
  classical
  refine uniform_core_rank e _ _ ?_ ?_
  · rw [← hl, ← hb]
    rfl
  · intro y hy x
    rw [Matrix.sub_apply, hL y hy x, hB y hy x, sub_zero]

theorem uniform_pad_rank [DecidableEq T] (e : S ↪ T) (M : Matrix S S ℂ)
    (B : Matrix T T ℂ) (A : Matrix S S ℂ) (hb : B.submatrix e e = A)
    (hB : ∀ y, y ∉ Set.range e → ∀ x, B y (e x) = 0) :
    (padMatrix e M - B).rank ≤ (M - A).rank + (Fintype.card T - Fintype.card S) := by
  refine uniform_rank e _ _ _ _ ?_ hb ?_ hB
  · ext i j
    exact inclusion_conjugate_entry e M i j
  · intro y hy x
    have hne (z : S) : y ≠ e z := fun he => hy ⟨z,he.symm⟩
    simp [padMatrix, Matrix.mul_apply, inclusion, hne]

end Q484.Tensor
