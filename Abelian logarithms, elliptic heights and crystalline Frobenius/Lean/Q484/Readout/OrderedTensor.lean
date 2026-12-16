import Mathlib

namespace Q484.Readout
open Matrix
noncomputable section

variable (K : Type) [CommRing K] (I : Type) [Fintype I] [DecidableEq I] (k : ℕ)

private def orderedMatrix (f : (I → K) ≃ₗ[K] (I → K)) :
    Matrix (Fin k → I) (Fin k → I) K :=
  Matrix.of fun x y => ∏ i, LinearMap.toMatrix' f.toLinearMap (x i) (y i)

private theorem orderedMatrix_one : orderedMatrix K I k 1 = 1 := by
  ext x y
  change (∏ i, LinearMap.toMatrix' (LinearMap.id : (I → K) →ₗ[K] (I → K)) (x i) (y i)) =
    (1 : Matrix (Fin k → I) (Fin k → I) K) x y
  rw [LinearMap.toMatrix'_id]
  by_cases h : x = y
  · subst y
    simp
  · have hn : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    obtain ⟨i, hi⟩ := hn
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem orderedMatrix_mul (f g : (I → K) ≃ₗ[K] (I → K)) :
    orderedMatrix K I k (f * g) = orderedMatrix K I k f * orderedMatrix K I k g := by
  ext x y
  change (∏ i, LinearMap.toMatrix' (f.toLinearMap.comp g.toLinearMap) (x i) (y i)) = _
  rw [LinearMap.toMatrix'_comp]
  simp only [Matrix.mul_apply, orderedMatrix, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

private def orderedEquiv (f : (I → K) ≃ₗ[K] (I → K)) :
    ((Fin k → I) → K) ≃ₗ[K] ((Fin k → I) → K) where
  toLinearMap := (orderedMatrix K I k f).mulVecLin
  invFun := (orderedMatrix K I k f⁻¹).mulVec
  left_inv z := by
    change (orderedMatrix K I k f⁻¹) *ᵥ ((orderedMatrix K I k f) *ᵥ z) = z
    rw [mulVec_mulVec, ← orderedMatrix_mul, inv_mul_cancel, orderedMatrix_one, one_mulVec]
  right_inv z := by
    change (orderedMatrix K I k f) *ᵥ ((orderedMatrix K I k f⁻¹) *ᵥ z) = z
    rw [mulVec_mulVec, ← orderedMatrix_mul, mul_inv_cancel, orderedMatrix_one, one_mulVec]

def orderedTensor :
    ((I → K) ≃ₗ[K] (I → K)) →* (((Fin k → I) → K) ≃ₗ[K] ((Fin k → I) → K)) where
  toFun := orderedEquiv K I k
  map_one' := by
    apply LinearEquiv.ext
    intro z
    change (orderedMatrix K I k 1) *ᵥ z = z
    rw [orderedMatrix_one, one_mulVec]
  map_mul' f g := by
    apply LinearEquiv.ext
    intro z
    change (orderedMatrix K I k (f * g)) *ᵥ z =
      (orderedMatrix K I k f) *ᵥ ((orderedMatrix K I k g) *ᵥ z)
    rw [mulVec_mulVec, orderedMatrix_mul]

theorem orderedTensor_apply (f : (I → K) ≃ₗ[K] (I → K)) (z : (Fin k → I) → K) :
    orderedTensor K I k f z =
      (Matrix.of (fun x y : Fin k → I =>
        ∏ i, LinearMap.toMatrix' f.toLinearMap (x i) (y i))).mulVec z := rfl

end
end Q484.Readout

