import Q484.Local.SharedWave
import Q484.General.ColumnChart

namespace Q484.General
open MvPolynomial
variable {F X J W : Type} [Field F] [Fintype X] [DecidableEq X]

theorem shared_shift_sum (τ : F →+* ℂ) (a : W → F) (S : Finset J)
    (shift : J → Matrix X X (MvPolynomial W F)) (corr : Matrix X X F)
    (lift : J → Matrix X X F) (w : J → F) (c : Matrix X X F) :
    (((∑ j ∈ S, (C (w j) : MvPolynomial W F) •
      (shift j * corr.map C + (lift j).map C)) + c.map C).map (eval a)).map τ =
    (((∑ j ∈ S, (C (w j) : MvPolynomial W F) • shift j) + c.map C).map (eval a)).map τ +
    (∑ j ∈ S, τ (w j) • ((shift j).map (eval a)).map τ) * (corr.map τ - 1) +
    ∑ j ∈ S, τ (w j) • (lift j).map τ := by
  have ev (op : J → Matrix X X (MvPolynomial W F)) :
      (((∑ j ∈ S, (C (w j) : MvPolynomial W F) • op j) + c.map C).map (eval a)).map τ =
      (∑ j ∈ S, τ (w j) • ((op j).map (eval a)).map τ) + c.map τ := by
    ext x y : 1
    simp [Matrix.sum_apply,map_sum]
  rw [ev,ev,Matrix.mul_sub,Matrix.mul_one,Finset.sum_mul]
  simp only [column_op_eval,smul_add,Finset.sum_add_distrib,Matrix.smul_mul]
  abel

theorem shared_shift_error (τ : F →+* ℂ) (S : Finset J) (w : J → F)
    (lift : J → Matrix X X F) (ε : J → ℝ)
    (h : ∀ j ∈ S, ∀ x y, ‖(lift j).map τ x y‖ ≤ ε j) (x y : X) :
    ‖(∑ j ∈ S, τ (w j) • (lift j).map τ) x y‖ ≤ ∑ j ∈ S, ‖τ (w j)‖ * ε j := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [Matrix.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (h j hj x y) (norm_nonneg _)
end Q484.General

