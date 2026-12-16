import Q484.Smooth.TensorWave

namespace Q484.Compression
open Q484.Smooth

variable (R : Type*) [Fintype R] [DecidableEq R] (N : ℕ) [NeZero N]

theorem tensorWave_inv_mul : (tensorWave R N)⁻¹ * tensorWave R N = 1 := by
  rw [Matrix.inv_eq_left_inv (tensorWave_left_inv R N)]
  exact tensorWave_left_inv R N

theorem tensorWave_mul_inv : tensorWave R N * (tensorWave R N)⁻¹ = 1 := by
  rw [Matrix.inv_eq_left_inv (tensorWave_left_inv R N), tensorWave, piMatrix_mul]
  simp only [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (waveMatrix_det_ne_zero N))]
  exact piMatrix_one (fun _ : R => Fin N)

end Q484.Compression
