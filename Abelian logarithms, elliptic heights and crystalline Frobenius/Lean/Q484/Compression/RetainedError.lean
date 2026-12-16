import Q484.Compression.RetainedExp
import Q484.Compression.BoxCount

namespace Q484.Compression
open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

theorem retained_error (P P' : MvPolynomial σ ℂ) {E : ℝ}
    (h : ∀ d, ‖P'.coeff d - P.coeff d‖ ≤ E) (i j : RetainedBox full m J) :
    ‖retainedMatrix full m J (polyMul P') i j -
      retainedMatrix full m J (polyMul P) i j‖ ≤ E := by
  unfold retainedMatrix boxMatrix
  rw [retained_mul_coeff, retained_mul_coeff]
  split
  · exact h _
  · rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans (h 0)

theorem retained_block_error {α : Type*} [DecidableEq α]
    (P P' : α → MvPolynomial σ ℂ) {E : ℝ}
    (h : ∀ a d, ‖(P' a).coeff d - (P a).coeff d‖ ≤ E)
    (i j : RetainedBox full m J × α) :
    ‖Matrix.blockDiagonal (fun a => retainedMatrix full m J (polyMul (P' a))) i j -
      Matrix.blockDiagonal (fun a => retainedMatrix full m J (polyMul (P a))) i j‖ ≤ E := by
  rw [Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  split
  · exact retained_error full m J _ _ (h _) _ _
  · rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans (h i.2 0)

end Q484.Compression
