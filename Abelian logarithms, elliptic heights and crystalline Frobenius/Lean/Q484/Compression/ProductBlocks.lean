import Mathlib

namespace Q484.Compression

variable {X Y C η : Type*} [DecidableEq C] [DecidableEq η]

/-- Collect the two block labels without changing the index inside a block. -/
theorem product_blocks (e : X ≃ Y × C) (A : η → Matrix X X ℂ)
    (B : η → C → Matrix Y Y ℂ)
    (h : ∀ k, A k = (Matrix.blockDiagonal (B k)).submatrix e e) :
    Matrix.blockDiagonal A =
      (Matrix.blockDiagonal (fun p : C × η => B p.2 p.1)).submatrix
        ((e.prodCongr (Equiv.refl η)).trans (Equiv.prodAssoc Y C η))
        ((e.prodCongr (Equiv.refl η)).trans (Equiv.prodAssoc Y C η)) := by
  ext ⟨x,k⟩ ⟨y,l⟩
  change Matrix.blockDiagonal A (x,k) (y,l) =
    Matrix.blockDiagonal (fun p : C × η => B p.2 p.1)
      ((e x).1,(e x).2,k) ((e y).1,(e y).2,l)
  by_cases hk : k = l
  · subst l
    by_cases hc : (e x).2 = (e y).2 <;>
      simp [Matrix.blockDiagonal_apply, h, hc]
  · simp [Matrix.blockDiagonal_apply, hk]

end Q484.Compression
