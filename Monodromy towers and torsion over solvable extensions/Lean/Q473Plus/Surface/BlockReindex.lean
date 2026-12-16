import Mathlib

namespace Q473Plus.Surface
open Matrix

def blockIndex (n : ℕ) : Fin (2*n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

variable (R : Type*) [CommRing R] (n : ℕ)

def blockMatrix : Matrix (Fin (2*n)) (Fin (2*n)) R ≃+*
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.reindexRingEquiv R (blockIndex n)

def blockVector : (Fin (2*n) → R) ≃ₗ[R] (Fin n ⊕ Fin n → R) where
  toFun v i := v ((blockIndex n).symm i)
  invFun v i := v (blockIndex n i)
  left_inv := by intro v; funext i; simp
  right_inv := by intro v; funext i; simp
  map_add' := by intro v w; rfl
  map_smul' := by intro a v; rfl

def blockGL : Matrix.GeneralLinearGroup (Fin (2*n)) R ≃*
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R :=
  Units.mapEquiv (blockMatrix R n)

theorem blockMatrix_continuous [TopologicalSpace R] : Continuous (blockMatrix R n) := by
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem ((blockIndex n).symm i) ((blockIndex n).symm j)

theorem blockMatrix_symm_continuous [TopologicalSpace R] : Continuous (blockMatrix R n).symm := by
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem (blockIndex n i) (blockIndex n j)

theorem blockVector_continuous [TopologicalSpace R] : Continuous (blockVector R n) :=
  continuous_pi fun i => continuous_apply ((blockIndex n).symm i)

theorem blockVector_symm_continuous [TopologicalSpace R] : Continuous (blockVector R n).symm :=
  continuous_pi fun i => continuous_apply (blockIndex n i)

theorem blockGL_continuous [TopologicalSpace R] : Continuous (blockGL R n) := by
  apply Units.continuous_iff.mpr
  exact ⟨(blockMatrix_continuous R n).comp Units.continuous_val,
    (blockMatrix_continuous R n).comp Units.continuous_coe_inv⟩

theorem blockGL_symm_continuous [TopologicalSpace R] : Continuous (blockGL R n).symm := by
  apply Units.continuous_iff.mpr
  exact ⟨(blockMatrix_symm_continuous R n).comp Units.continuous_val,
    (blockMatrix_symm_continuous R n).comp Units.continuous_coe_inv⟩

variable {R n}

theorem blockMatrix_transpose (X : Matrix (Fin (2*n)) (Fin (2*n)) R) :
    blockMatrix R n Xᵀ = (blockMatrix R n X)ᵀ := rfl

theorem blockMatrix_mulVec (X : Matrix (Fin (2*n)) (Fin (2*n)) R) (v : Fin (2*n) → R) :
    blockVector R n (X *ᵥ v) = blockMatrix R n X *ᵥ blockVector R n v := by
  funext i
  change (∑ j, X ((blockIndex n).symm i) j * v j) =
    ∑ j, X ((blockIndex n).symm i) ((blockIndex n).symm j) * v ((blockIndex n).symm j)
  exact ((blockIndex n).symm.sum_comp (fun j => X ((blockIndex n).symm i) j * v j)).symm

theorem blockMatrix_transpose_mulVec (X : Matrix (Fin (2*n)) (Fin (2*n)) R) (v : Fin (2*n) → R) :
    blockVector R n (Xᵀ *ᵥ v) = (blockMatrix R n X)ᵀ *ᵥ blockVector R n v := by
  rw [blockMatrix_mulVec,blockMatrix_transpose]

end Q473Plus.Surface
