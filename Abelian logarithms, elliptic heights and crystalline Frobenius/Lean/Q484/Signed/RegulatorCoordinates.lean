import Mathlib

namespace Q484.Signed

open Matrix Module

variable {E L ι : Type*} [AddCommGroup E] [Module ℚ E]
    [Field L] [CharZero L] [Fintype ι]

theorem regulator_coordinates (q : E →ₗ[ℚ] L) (H : E →ₗ[ℚ] E →ₗ[ℚ] L)
    {b b' : ι → E} {M : Matrix ι ι ℚ}
    (hb : ∀ j, b' j = ∑ i, M i j • b i) :
    q ∘ b' = (M.map (algebraMap ℚ L))ᵀ *ᵥ (q ∘ b) ∧
    Matrix.of (fun i j => H (b' i) (b' j)) =
      (M.map (algebraMap ℚ L))ᵀ * Matrix.of (fun i j => H (b i) (b j)) *
        M.map (algebraMap ℚ L) := by
  constructor
  · funext j
    simp only [Function.comp_apply, hb, map_sum, map_smul, Algebra.smul_def,
      mulVec, dotProduct, transpose_apply, Matrix.map_apply]
  · ext i j
    simp only [of_apply, hb, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.map_apply,
      Finset.sum_mul, Finset.mul_sum, Algebra.smul_def]

    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring

theorem regulator_basis_change [DecidableEq ι] (b b' : Basis ι ℚ E) :
    ∃ M D : Matrix ι ι ℚ, M * D = 1 ∧ D * M = 1 ∧
      ∀ j, b' j = ∑ i, M i j • b i := by
  refine ⟨b.toMatrix b', b'.toMatrix b, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, fun j => ?_⟩
  exact (b.sum_repr (b' j)).symm

end Q484.Signed

