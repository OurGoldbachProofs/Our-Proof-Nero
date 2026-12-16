import Q484.Corners.BlockShift

namespace Q484.Corners

variable {Λ₀ W₀ Λ W : Type*}

def pairEquiv (X I : Type*) (b : (Λ₀ × W₀) ≃ (Λ × W)) :
    (X × Λ₀ × W₀ × I) ≃ (X × Λ × W × I) where
  toFun p := (p.1, (b (p.2.1,p.2.2.1)).1, (b (p.2.1,p.2.2.1)).2, p.2.2.2)
  invFun p := (p.1, (b.symm (p.2.1,p.2.2.1)).1, (b.symm (p.2.1,p.2.2.1)).2, p.2.2.2)
  left_inv p := by simp
  right_inv p := by simp

def reorderEquiv (X I : Type*) (b : (Λ₀ × W₀) ≃ (Λ × W)) :
    (X × Λ₀ × W₀ × I) ≃ (((X × Λ) × W) × I) :=
  (pairEquiv X I b).trans (boxEquiv X Λ W I)

theorem reorder_mul {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (e : Z ≃ Y) (C : Matrix X Y ℂ) (B : Matrix Y Y ℂ) (R : Matrix Y X ℂ) :
    C.submatrix id e * B.submatrix e e * R.submatrix e id = C * B * R := by
  have h : C.submatrix id e * B.submatrix e e = (C * B).submatrix id e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp (fun y => C i y * B y (e j))
  rw [h]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact e.sum_comp (fun y => (C * B) i y * R y j)

end Q484.Corners

