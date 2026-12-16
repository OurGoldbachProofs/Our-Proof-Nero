import Q484.Local.FiniteRows

namespace Q484.Local
noncomputable section
variable {I D F : Type*} [Field F] [DecidableEq D] {t c : ℕ}

/-- A single global interpolation matrix, in the row numbering of the
receiving place. The change of numbering is independent of frequency. -/
def reindexedCorrection (e : I ≃ Fin t × D) (V : Matrix (Fin c) (Fin t) F) :
    Matrix I I F :=
  (1 - rowTensor D (rowVandermonde (rowNode (s := t) F) c * V) :
    Matrix (Fin t × D) (Fin t × D) F).submatrix e e

theorem reindexedCorrection_mul [Fintype I] [Fintype D]
    (e : I ≃ Fin t × D) (V : Matrix (Fin c) (Fin t) F) (A : Matrix I I F) (i j : I) :
    (A * reindexedCorrection e V) i j =
      (A.submatrix e.symm e.symm *
        (1 - rowTensor D (rowVandermonde (rowNode (s := t) F) c * V))) (e i) (e j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  simp only [reindexedCorrection, Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem reindexedCorrection_rank [Fintype I] [DecidableEq I] [Fintype D]
    (e : I ≃ Fin t × D) (V : Matrix (Fin c) (Fin t) F) :
    (1 - reindexedCorrection e V).rank ≤ c * Fintype.card D := by
  let W := rowTensor D (rowVandermonde (rowNode (s := t) F) c * V)
  have h : 1 - reindexedCorrection e V = (1 - (1 - W)).submatrix e e := by
    ext i j
    simp only [reindexedCorrection, Matrix.sub_apply, Matrix.submatrix_apply, W,
      Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [h, Matrix.rank_submatrix]
  simpa only [W, Fintype.card_fin] using
    (commonCorrection_rank (D := D) (rowVandermonde (rowNode (s := t) F) c) V)
end
end Q484.Local

