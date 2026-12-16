import Q484.Compression.Model

namespace Q484.Smooth

variable {I Y S : Type*} [DecidableEq I]

/-- Pull both block indices back along the same frequency permutation. -/
theorem blockCharacter_permute (B : I → Matrix Y Y ℂ) (e : Equiv.Perm I) :
    (Matrix.blockDiagonal B).submatrix (Prod.map id e) (Prod.map id e) =
      Matrix.blockDiagonal (fun i => B (e i)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [Matrix.blockDiagonal, Matrix.submatrix, Equiv.apply_eq_iff_eq]

variable [Fintype I] [Fintype Y] [DecidableEq Y]

/-- Left and right permutation matrices implementing the same pullback. -/
theorem blockCharacter_conjugate (B : I → Matrix Y Y ℂ) (e : Equiv.Perm I) :
    (1 : Matrix (Y × I) (Y × I) ℂ).submatrix (Prod.map id e) id *
      Matrix.blockDiagonal B *
      (1 : Matrix (Y × I) (Y × I) ℂ).submatrix id (Prod.map id e) =
      Matrix.blockDiagonal (fun i => B (e i)) := by
  rw [← blockCharacter_permute B e]
  ext x y
  simp [Matrix.mul_apply, Matrix.submatrix, Matrix.one_apply, ite_mul, mul_ite]

theorem blockCharacter_prod (B : S → I → Matrix Y Y ℂ) (w : List S) :
    (w.map fun s => Matrix.blockDiagonal (B s)).prod =
      Matrix.blockDiagonal (fun i => (w.map fun s => B s i).prod) := by
  induction w with
  | nil => exact Matrix.blockDiagonal_one.symm
  | cons s w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih]
    exact (Matrix.blockDiagonal_mul (B s) (fun i => (w.map fun t => B t i).prod)).symm

theorem blockCharacter_word (B : S → I → Matrix Y Y ℂ) (w : List S) (e : Equiv.Perm I) :
    ((w.map fun s => Matrix.blockDiagonal (B s)).prod).submatrix
      (Prod.map id e) (Prod.map id e) =
      Matrix.blockDiagonal (fun i => (w.map fun s => B s (e i)).prod) := by
  rw [blockCharacter_prod, blockCharacter_permute]

end Q484.Smooth
