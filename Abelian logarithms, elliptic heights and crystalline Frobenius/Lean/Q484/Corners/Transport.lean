import Q484.Corners.Finite

noncomputable section
namespace Q484.Corners

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem finitePull_conjugate (e : Equiv.Perm X) (A : Matrix X X ℂ) :
    finitePull e * A * finitePull e.symm = A.submatrix e e := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e y) (Finset.mem_univ _)]
  · simp [Matrix.mul_apply, finitePull, ite_mul]
  · intro z _ hz
    have hn : e.symm z ≠ y := fun h => hz (e.symm_apply_eq.mp h)
    simp [finitePull, hn]

theorem finitePull_rank_le (e : Equiv.Perm X) (E : Matrix X X ℂ) :
    (finitePull e * E * finitePull e.symm).rank ≤ E.rank := by
  rw [finitePull_conjugate]
  exact Matrix.rank_submatrix_le _ _ _

theorem finitePull_blockDiagonal (π : Equiv.Perm I) (A : I → Matrix X X ℂ) :
    let e := Equiv.prodCongr (Equiv.refl X) π
    finitePull e * Matrix.blockDiagonal A * finitePull e.symm =
      Matrix.blockDiagonal (A ∘ π) := by
  intro e
  rw [finitePull_conjugate]
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [e, Matrix.blockDiagonal_apply, π.injective.eq_iff]

theorem finitePull_blockError (π : Equiv.Perm I) (A : I → Matrix X X ℂ)
    (B : Matrix (X × I) (X × I) ℂ) :
    let e := Equiv.prodCongr (Equiv.refl X) π
    (finitePull e * B * finitePull e.symm - Matrix.blockDiagonal (A ∘ π)).rank ≤
      (B - Matrix.blockDiagonal A).rank := by
  intro e
  have he : finitePull e * Matrix.blockDiagonal A * finitePull e.symm =
      Matrix.blockDiagonal (A ∘ π) := finitePull_blockDiagonal π A
  rw [← he, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact finitePull_rank_le e _

end Q484.Corners
