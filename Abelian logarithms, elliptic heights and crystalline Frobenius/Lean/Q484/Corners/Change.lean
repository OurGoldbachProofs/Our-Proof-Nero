import Mathlib

noncomputable section
namespace Q484.Corners

variable {A Y Y' : Type*} [Fintype A] [Fintype Y] [Fintype Y']
  [DecidableEq A] [DecidableEq Y] [DecidableEq Y']
  (e : Y ≃ Y') (V : Matrix A Y ℂ) (L D : Matrix Y Y ℂ) (A' : Matrix Y A ℂ)

def changeC := (V * L).submatrix id e.symm
def changeR := (D * A').submatrix e.symm id

theorem changeC_restore : (changeC e V L).submatrix id e = V * L := by
  ext i j
  simp [changeC]

theorem changeR_restore : (changeR e D A').submatrix e id = D * A' := by
  ext i j
  simp [changeR]

theorem change_rc (hAV : A' * V = 1) (hDL : D * L = 1) :
    changeR e D A' * changeC e V L = 1 := by
  have h : (D * A') * (V * L) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc D A' V, hAV, Matrix.mul_one, hDL]
  ext i j
  have he := congrArg (fun M : Matrix Y Y ℂ => M (e.symm i) (e.symm j)) h
  change ((D * A') * (V * L)) (e.symm i) (e.symm j) =
    (1 : Matrix Y Y ℂ) (e.symm i) (e.symm j) at he
  rw [Matrix.mul_apply] at he
  rw [Matrix.mul_apply]
  simpa only [changeR, changeC, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    e.symm.injective.eq_iff] using he

theorem change_cr (hVA : V * A' = 1) (hLD : L * D = 1) :
    changeC e V L * changeR e D A' = 1 := by
  have h : (V * L) * (D * A') = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V L D, hLD, Matrix.mul_one, hVA]
  refine Eq.trans ?_ h
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact e.symm.sum_comp (fun y => (V * L) i y * (D * A') y j)

private theorem change_mul_bound {P Q : Type*} (M : Matrix P Y ℂ) (T : Matrix Y Q ℂ)
    {a b : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ a) (hT : ∀ i j, ‖T i j‖ ≤ b) (i : P) (j : Q) :
    ‖(M * T) i j‖ ≤ (Fintype.card Y : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _y : Y, a * b := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul]
      exact mul_le_mul (hM i y) (hT y j) (norm_nonneg _) ((norm_nonneg _).trans (hM i y))
    _ = _ := by simp

theorem changeC_bound {a b : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ a) (hL : ∀ i j, ‖L i j‖ ≤ b)
    (i : A) (j : Y') :
    ‖changeC e V L i j‖ ≤ (Fintype.card Y : ℝ) * (a * b) :=
  change_mul_bound V L hV hL i (e.symm j)

theorem changeR_bound {a b : ℝ} (hD : ∀ i j, ‖D i j‖ ≤ a) (hA : ∀ i j, ‖A' i j‖ ≤ b)
    (i : Y') (j : A) :
    ‖changeR e D A' i j‖ ≤ (Fintype.card Y : ℝ) * (a * b) :=
  change_mul_bound D A' hD hA (e.symm i) j

end Q484.Corners
