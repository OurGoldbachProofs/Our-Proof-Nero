import Mathlib

namespace Q484.Local

variable {I G D R : Type*} {t : G → ℕ} [DecidableEq G]
    (idx : I ≃ Σ g, Fin (t g) × D)

section
variable [Zero R] (M : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) R)

def sumGrid : Matrix I I R :=
  (Matrix.blockDiagonal' M).submatrix idx idx

@[simp] theorem sumGrid_diag (g : G) (i j : Fin (t g) × D) :
    sumGrid idx M (idx.symm ⟨g,i⟩) (idx.symm ⟨g,j⟩) = M g i j := by
  simp [sumGrid]

theorem sumGrid_offdiag {g h : G} (hne : g ≠ h)
    (i : Fin (t g) × D) (j : Fin (t h) × D) :
    sumGrid idx M (idx.symm ⟨g,i⟩) (idx.symm ⟨h,j⟩) = 0 := by
  simp only [sumGrid, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact Matrix.blockDiagonal'_apply_ne M i j hne

theorem sumGrid_map {S : Type*} [Zero S] (f : R → S) (hf : f 0 = 0) :
    (sumGrid idx M).map f = sumGrid idx (fun g => (M g).map f) := by
  unfold sumGrid
  rw [← Matrix.blockDiagonal'_map M f hf]
  rfl

theorem sumGrid_entry (P : R → Prop) (hz : P 0)
    (hm : ∀ g i j, P (M g i j)) (i j : I) : P (sumGrid idx M i j) := by
  obtain ⟨⟨g,x⟩, rfl⟩ := idx.symm.surjective i
  obtain ⟨⟨h,y⟩, rfl⟩ := idx.symm.surjective j
  by_cases e : g = h
  · subst h
    rw [sumGrid_diag]
    exact hm _ _ _
  · rw [sumGrid_offdiag idx M e]
    exact hz

end

theorem sumGrid_mul [Semiring R] [Fintype G] [Fintype D] [Fintype I]
    (M N : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) R) :
    sumGrid idx M * sumGrid idx N = sumGrid idx (fun g => M g * N g) := by
  unfold sumGrid
  rw [Matrix.blockDiagonal'_mul]
  ext i j
  exact Equiv.sum_comp idx (fun k => Matrix.blockDiagonal' M (idx i) k *
    Matrix.blockDiagonal' N k (idx j))

theorem sumGrid_coeff {V : Type*} [CommSemiring R]
    (M : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V R))
    (d : V →₀ ℕ) :
    (sumGrid idx M).map (fun q => q.coeff d) =
      sumGrid idx (fun g => (M g).map (fun q => q.coeff d)) :=
  sumGrid_map idx M (fun q => q.coeff d) (by simp)

end Q484.Local
