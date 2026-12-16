import Q484.Compression.DistinguishedLift
import Q484.Compression.DistinguishedProduct
import Q484.Compression.GridDiagonal

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {H m N s : ℕ} {Y : Fin m → Type*} {I : Type*}
    [Fintype I] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (e : I ≃ Fin H × (∀ j, Y j))
    (L : ∀ j, Matrix (Y j) (Fin N) ℂ) (R : ∀ j, Matrix (Fin N) (Y j) ℂ)

def gridLeft : Matrix I (testGrid H m N) ℂ :=
  ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix L).submatrix e id

def gridRight : Matrix (testGrid H m N) I ℂ :=
  ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix R).submatrix id e

set_option maxHeartbeats 900000 in
theorem gridStation_rank (x : ℝ) (t : Fin (m*s) × Bool)
    (M : ∀ j, Matrix (Y j) (Y j) ℂ)
    (hoff : ∀ j, j ≠ gridActive t → M j = L j * R j) :
    let a := gridActive t
    (gridLeft e L * Matrix.diagonal (gridValue N s m H x t) * gridRight e R -
      distinguishedLift e (piMatrix M)).rank ≤
      H * ((L a * Matrix.diagonal (gridFactor N s m x t a) * R a - M a).rank *
        ∏ k ∈ Finset.univ.erase a, Fintype.card (Y k)) := by
  intro a
  let f := gridFactor N s m x t
  let B := fun j => L j * Matrix.diagonal (f j) * R j
  have heq : gridLeft e L * Matrix.diagonal (gridValue N s m H x t) * gridRight e R =
      distinguishedLift e (piMatrix B) := by
    have hg : gridValue N s m H x t =
        fun y : testGrid H m N => ∏ j, f j (y.2 j) :=
      funext (gridValue_prod N s m H x t)
    rw [hg]
    refine (distinguishedLift_diagonal e (piMatrix L) (piMatrix R)
      (fun y : Fin m → Fin N => ∏ j, f j (y j))).trans ?_
    rw [← piMatrix_diagonal f, piMatrix_mul, piMatrix_mul]
  rw [heq]
  refine (distinguishedLift_rank_sub e _ _).trans (Nat.mul_le_mul_left H
    (rank_piMatrix_difference_single B M a ?_))
  intro j hj
  rw [hoff j hj]
  unfold B f
  rw [gridFactor_inactive N s m x t j hj]
  simp

end Q484.Compression
