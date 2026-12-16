import Q484.General.DiscardRank
import Q484.Smooth.GlobalShiftJointRank
import Q484.Upper.LetterBlocks
namespace Q484.General
open Q484.Smooth Q484.Compression Q484.Upper
open scoped Classical
set_option maxHeartbeats 1500000

theorem rank_map_lower {K F X : Type} [Field K] [Field F] [Fintype X]
    (τ : K →+* F) (A : Matrix X X K) : A.rank ≤ (A.map τ).rank := by
  obtain ⟨r,c,h⟩ := Q484.Local.exists_rank_minor A
  have hd : ((A.map τ).submatrix r c).det ≠ 0 := by
    change (τ.mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← τ.map_det]
    exact fun hz => h (τ.injective (hz.trans (map_zero τ).symm))
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

theorem joint_block_difference {K R G : Type} [Field K] [Fintype R] [DecidableEq R]
    [Fintype G] [DecidableEq G] {d J s : ℕ} (Λ T : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype T] [DecidableEq T] (τ : K →+* ℂ)
    (U V : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (h : ∀ r, (U r - V r).rank ≤ s) :
    (globalBlocks (fun _ : Λ => globalShiftJointField T U) -
      globalBlocks (fun _ : Λ => globalShiftJointField T V)).rank ≤
      Fintype.card Λ * (Fintype.card T * (Fintype.card R * s * Fintype.card (JetIndex d J × G) ^
        (Fintype.card R - 1))) := by
  refine (rank_map_lower τ _).trans ?_
  have he {X : Type} (A B : Matrix X X K) :
      (globalBlocks (fun _ : Λ => A) - globalBlocks (fun _ : Λ => B)).map τ =
        (Matrix.blockDiagonal (fun _ : Λ => A.map τ) -
          Matrix.blockDiagonal (fun _ : Λ => B.map τ)).submatrix Prod.swap Prod.swap := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j <;> simp [globalBlocks, Matrix.blockDiagonal_apply,h]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_blockDiagonal_sub_le _ _).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  apply Nat.mul_le_mul_left
  rw [globalShiftJointField_map, globalShiftJointField_map]
  exact globalShiftJoint_rank T _ _ (fun r => (mapped_difference_rank τ _ _).trans (h r))
end Q484.General
