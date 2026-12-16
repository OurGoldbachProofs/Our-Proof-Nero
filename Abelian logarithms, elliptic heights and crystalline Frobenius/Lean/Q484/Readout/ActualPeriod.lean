import Q484.Readout.Period
import Q484.Readout.Shear

namespace Q484.Readout
open Matrix
noncomputable section

variable {Idx V : Type} [Fintype Idx] [DecidableEq Idx] [AddCommGroup V] [Module ℂ V]
  (e : (Idx → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Idx → ℂ))

def periodMatrix : Matrix Idx Idx ℂ :=
  LinearMap.toMatrix' (e.trans t).toLinearMap

def scaledPeriod (τ : ℂ) : Matrix Idx Idx ℂ :=
  τ • (periodMatrix e t)⁻¹

theorem periodMatrix_apply (z : Idx → ℂ) :
    periodMatrix e t *ᵥ z = t (e z) := by
  rw [periodMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem periodMatrix_unit : IsUnit (periodMatrix e t).det := by
  let f := e.trans t
  have h : periodMatrix e t * LinearMap.toMatrix' f.symm.toLinearMap = 1 := by
    change LinearMap.toMatrix' f.toLinearMap * LinearMap.toMatrix' f.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have he : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro z
      exact f.apply_symm_apply z
    rw [he, LinearMap.toMatrix'_id]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_ne_zero.mpr fun hz => by rw [hz, zero_mul] at hd; exact zero_ne_one hd

theorem scaledPeriod_unit {τ : ℂ} (hτ : τ ≠ 0) : IsUnit (scaledPeriod e t τ).det :=
  period_det_isUnit _ _ (periodMatrix_unit e t) hτ

theorem scaledPeriod_marked (τ : ℂ) (u : V) :
    scaledPeriod e t τ *ᵥ t u = τ • e.symm u := by
  have h : periodMatrix e t *ᵥ e.symm u = t u := by
    rw [periodMatrix_apply, e.apply_symm_apply]
  rw [← h, scaledPeriod, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (periodMatrix_unit e t), Matrix.one_mulVec]

theorem actualPeriod_readout (τ : ℂ) (u : V) :
    periodComparison (periodMatrix e t) (t u)
      (τ, -(scaledPeriod e t τ *ᵥ t u), scaledPeriod e t τ) =
      (τ, 0, τ • (1 : Matrix Idx Idx ℂ)) :=
  periodComparison_readout _ _ _ (periodMatrix_unit e t)

end
end Q484.Readout

