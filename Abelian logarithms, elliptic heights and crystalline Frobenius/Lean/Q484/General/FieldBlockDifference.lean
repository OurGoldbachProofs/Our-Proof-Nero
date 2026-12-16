import Q484.General.FieldProductRank
import Q484.Upper.LetterBlocks
namespace Q484.General
open Q484.Smooth Q484.Compression Q484.Upper
open scoped Kronecker Classical
set_option maxHeartbeats 1600000

theorem field_block_difference {K F R G : Type} [Field K] [Field F] [Fintype R] [DecidableEq R]
    [Fintype G] [DecidableEq G] {d J s : ℕ} (Λ T : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype T] [DecidableEq T] (ρ : K →+* F)
    (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (V : R → Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (h : ∀ r, ((U r).map ρ - V r).rank ≤ s) :
    ((globalBlocks (fun _ : Λ => globalShiftJointField T U)).map ρ -
      globalBlocks (fun _ : Λ => globalShiftJointField T V)).rank ≤
      Fintype.card Λ * (Fintype.card T * (Fintype.card R * s * Fintype.card (JetIndex d J × G) ^
        (Fintype.card R - 1))) := by
  let A := fun r => (U r).map ρ
  let D := fieldPi A - fieldPi V
  let f := multiJointRows T R G d J
  let M := ((1 : Matrix T T F) ⊗ₖ D).submatrix f f
  have he : (globalBlocks (fun _ : Λ => globalShiftJointField T U)).map ρ -
      globalBlocks (fun _ : Λ => globalShiftJointField T V) = (1 : Matrix Λ Λ F) ⊗ₖ M := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h₁ : i = j <;> by_cases h₂ : x.1.1 = y.1.1 <;>
      simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply, h₁, h₂,
        Matrix.kronecker_apply, Matrix.one_apply, M, f, multiJointRows, D, fieldPi_apply, A, map_prod]
  rw [he]
  refine (rank_kronecker_le _ _).trans (Nat.mul_le_mul (1 : Matrix Λ Λ F).rank_le_card_width ?_)
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_kronecker_le _ _).trans
    (Nat.mul_le_mul (1 : Matrix T T F).rank_le_card_width ?_))
  refine (rank_fieldPi_difference A V).trans ?_
  calc
    _ ≤ ∑ r : R, s * ∏ _i ∈ Finset.univ.erase r, Fintype.card (JetIndex d J × G) :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (h r)
    _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem, Nat.mul_assoc]
end Q484.General
