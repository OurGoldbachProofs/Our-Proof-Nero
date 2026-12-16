import Q484.Compression.BoxCount

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {σ Λ C G : Type*} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ) (e : Λ ≃ C × G)

def labelSplit :
    (RetainedBox full m J × (↥full → Λ)) ≃
      (((↥full → G) × RetainedBox full m J) × (↥full → C)) where
  toFun x := (((fun j => (e (x.2 j)).2), x.1), fun j => (e (x.2 j)).1)
  invFun y := (y.1.2, fun j => e.symm (y.2 j, y.1.1 j))
  left_inv := by
    rintro ⟨x,l⟩
    simp
  right_inv := by
    rintro ⟨⟨g,x⟩,c⟩
    simp

theorem labelSplit_blockDiagonal [DecidableEq Λ] [DecidableEq C] [DecidableEq G]
    (χ : (↥full → C) → (↥full → G) → ℂ)
    (A : (↥full → C) → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) :
    Matrix.blockDiagonal (fun l : ↥full → Λ =>
      χ (fun j => (e (l j)).1) (fun j => (e (l j)).2) • A (fun j => (e (l j)).1)) =
    (Matrix.blockDiagonal (fun c => Matrix.diagonal (χ c) ⊗ₖ A c)).submatrix
      (labelSplit full m J e) (labelSplit full m J e) := by
  ext ⟨x,l⟩ ⟨y,r⟩
  by_cases h : l = r
  · subst r
    simp [Matrix.blockDiagonal_apply, labelSplit, Matrix.diagonal_apply, smul_eq_mul]
  · by_cases hc : (fun j => (e (l j)).1) = (fun j => (e (r j)).1)
    · have hg : (fun j => (e (l j)).2) ≠ (fun j => (e (r j)).2) := by
        intro he
        apply h
        funext j
        exact e.injective (Prod.ext (congrFun hc j) (congrFun he j))
      simp [Matrix.blockDiagonal_apply, labelSplit, Matrix.diagonal_apply, h, hc, hg]
    · simp [Matrix.blockDiagonal_apply, labelSplit, h, hc]

end Q484.Compression
