import Q484.Smooth.WaveNorm
import Q484.Compression.ProductMatrix

namespace Q484.Smooth

open Q484.Compression

noncomputable def tensorWave (R : Type*) [Fintype R] (N : ℕ) [NeZero N] :
    Matrix (R → Fin N) (R → Fin N) ℂ :=
  piMatrix (X := fun _ : R => Fin N) (Y := fun _ : R => Fin N) (fun _ => waveMatrix N)

variable {R : Type*} [Fintype R] {N : ℕ} [NeZero N]

theorem tensorWave_apply (i a : R → Fin N) :
    tensorWave R N i a = ∏ r, waveMatrix N (i r) (a r) := rfl

theorem tensorWave_norm (i a : R → Fin N) : ‖tensorWave R N i a‖ = 1 := by
  simp [tensorWave_apply, norm_prod, waveMatrix_norm]

variable [DecidableEq R]

theorem tensorWave_left_inv (R : Type*) [Fintype R] [DecidableEq R] (N : ℕ) [NeZero N] :
    piMatrix (X := fun _ : R => Fin N) (Y := fun _ : R => Fin N)
      (fun _ => (waveMatrix N)⁻¹) * tensorWave R N = 1 := by
  rw [tensorWave, piMatrix_mul]
  simp only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (waveMatrix_det_ne_zero N))]
  exact piMatrix_one (fun _ : R => Fin N)

theorem tensorWave_inv_apply (i a : R → Fin N) :
    (tensorWave R N)⁻¹ i a = ∏ r, (waveMatrix N)⁻¹ (i r) (a r) := by
  rw [Matrix.inv_eq_left_inv (tensorWave_left_inv R N)]
  rfl

theorem tensorWave_inv_norm_le (i a : R → Fin N) :
    ‖(tensorWave R N)⁻¹ i a‖ ≤ 1 := by
  rw [tensorWave_inv_apply, norm_prod]
  calc
    _ ≤ ∏ _r : R, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => waveMatrix_inv_norm _ _)
    _ = 1 := by simp

end Q484.Smooth

