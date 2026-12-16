import Q484.Compression.KronBasis

namespace Q484.Compression
open scoped Kronecker

variable {H : ℕ} {I X Y : Type*}

theorem fullLift_entry {A : Matrix Y X ℂ} {B : ℝ} (ha : ∀ y x, ‖A y x‖ ≤ B)
    (i : Fin H × Y) (j : Fin H × X) :
    ‖((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ A) i j‖ ≤ B := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]
    exact ha _ _
  · rw [zero_mul, norm_zero]
    exact (norm_nonneg _).trans (ha i.2 j.2)

theorem fullLift [Fintype I] [Fintype X] [Fintype Y] [DecidableEq X]
    (e : I ≃ Fin H × Y) (L : Matrix Y X ℂ) (R : Matrix X Y ℂ)
    (h : R * L = 1) {B : ℝ} (hl : ∀ y x, ‖L y x‖ ≤ B) (hr : ∀ x y, ‖R x y‖ ≤ B) :
    ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ R).submatrix id e *
      ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ L).submatrix e id = 1 ∧
    (∀ i x, ‖(((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ L).submatrix e id) i x‖ ≤ B) ∧
    (∀ x i, ‖(((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ R).submatrix id e) x i‖ ≤ B) := by
  refine ⟨?_, fun i x => fullLift_entry hl (e i) x, fun x i => fullLift_entry hr x (e i)⟩
  let A := (1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ L
  let D := (1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ R
  have hd : D * A = 1 :=
    kron_retraction (1 : Matrix (Fin H) (Fin H) ℂ) 1 L R (Matrix.one_mul _) h
  ext x y
  calc
    _ = (D * A) x y := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact e.sum_comp (fun z => D x z * A z y)
    _ = _ := by rw [hd]

end Q484.Compression
