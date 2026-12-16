import Q484.Smooth.GlobalShiftProduct
import Q484.Compression.ProductRank
import Q484.Compression.KronRank

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

theorem globalShiftJoint_rank {R G : Type} [Fintype R] [DecidableEq R]
    [Fintype G] [DecidableEq G] {d J s : ℕ} (A : Type) [Fintype A] [DecidableEq A]
    (U L : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (h : ∀ r, (U r - L r).rank ≤ s) :
    (globalShiftJoint A U - globalShiftJoint A L).rank ≤
      Fintype.card A * (Fintype.card R * s * Fintype.card (JetIndex d J × G) ^
        (Fintype.card R - 1)) := by
  have he : globalShiftJoint A U - globalShiftJoint A L =
      ((1 : Matrix A A ℂ) ⊗ₖ (jointMatrix U - jointMatrix L)).submatrix
        (multiJointRows A R G d J) (multiJointRows A R G d J) := by
    ext i j : 1
    have kron {B C : Type} (P : Matrix B B ℂ) (V : Matrix C C ℂ) (u v : B × C) :
        (P ⊗ₖ V) u v = P u.1 v.1 * V u.2 v.2 := rfl
    simp only [globalShiftJoint, Matrix.sub_apply, Matrix.submatrix_apply, kron, mul_sub]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_kronecker_le _ _).trans
    (Nat.mul_le_mul (1 : Matrix A A ℂ).rank_le_card_width ?_))
  unfold jointMatrix
  refine (rank_piMatrix_difference _ _).trans ?_
  calc
    _ ≤ ∑ r : R, s * ∏ _i ∈ Finset.univ.erase r, Fintype.card (JetIndex d J × G) :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (h r)
    _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem, Nat.mul_assoc]

end Q484.Smooth
