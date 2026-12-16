import Mathlib

noncomputable section
namespace Q484.Compression
open scoped Kronecker

variable {X P η : Type*} [DecidableEq η]

def markedBlock (Q : Matrix P P ℂ) (k : η) : Matrix (P × η) (P × η) ℂ :=
  Matrix.blockDiagonal (fun j => if j = k then Q else 0)

theorem markedBlock_apply (Q : Matrix P P ℂ) (k : η) (p q : P) (i j : η) :
    markedBlock Q k (p,i) (q,j) = if i = j then (if i = k then Q p q else 0) else 0 := by
  by_cases h : i = j
  · subst j
    by_cases hk : i = k <;> simp [markedBlock, Matrix.blockDiagonal_apply, hk]
  · simp [markedBlock, Matrix.blockDiagonal_apply, h, Ne.symm h]

theorem blockDiagonal_kronecker_markedBlock [Fintype η] (B : η → Matrix X X ℂ)
    (Q : η → Matrix P P ℂ) :
    Matrix.blockDiagonal (fun k => B k ⊗ₖ Q k) =
      (∑ k, B k ⊗ₖ markedBlock (Q k) k).submatrix
        (Equiv.prodAssoc X P η) (Equiv.prodAssoc X P η) := by
  ext ⟨⟨x,p⟩,i⟩ ⟨⟨y,q⟩,j⟩
  change Matrix.blockDiagonal (fun k => B k ⊗ₖ Q k) ((x,p),i) ((y,q),j) =
    (∑ k, B k ⊗ₖ markedBlock (Q k) k) (x,p,i) (y,q,j)
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal_apply, Matrix.kronecker_apply, markedBlock_apply]
    · intro k _ hk
      simp [Matrix.kronecker_apply, markedBlock_apply, Ne.symm hk]
    · simp
  · simp [Matrix.blockDiagonal_apply, Matrix.kronecker_apply, markedBlock_apply, h, Ne.symm h]

end Q484.Compression
