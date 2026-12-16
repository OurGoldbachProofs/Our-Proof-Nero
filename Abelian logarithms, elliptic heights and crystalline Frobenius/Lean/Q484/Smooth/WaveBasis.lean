import Q484.Smooth.Cyclic

namespace Q484.Smooth

variable {N : ℕ} [NeZero N]

noncomputable def waveNode (a : Fin N) : ℂ :=
  bitCharacter 1 ((a.val : ℝ) / N)

theorem waveNode_injective : Function.Injective (waveNode (N := N)) := by
  intro a b h
  unfold waveNode bitCharacter at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : (a.val : ℝ) = b.val + (k : ℝ) * N := by
    apply_fun Complex.im at hk
    simp [Complex.mul_im, Complex.mul_re] at hk
    field_simp at hk
    nlinarith
  have hi : (a.val : ℤ) = b.val + k * N := by exact_mod_cast he
  apply Fin.ext
  rcases lt_trichotomy k 0 with hneg | hz | hpos
  · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
      (Int.natCast_nonneg N)
    omega
  · rw [hz, zero_mul] at hi
    omega
  · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
      (Int.natCast_nonneg N)
    omega

noncomputable def waveMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i a => cyclicWave a i

theorem waveMatrix_vandermonde :
    waveMatrix N = (Matrix.vandermonde (waveNode (N := N))).transpose := by
  ext i a : 1
  rw [Matrix.transpose_apply, Matrix.vandermonde_apply]
  change cyclicWave a i = waveNode a ^ i.val
  unfold cyclicWave waveNode bitCharacter
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem waveMatrix_det_ne_zero (N : ℕ) [NeZero N] :
    (waveMatrix N).det ≠ 0 := by
  rw [waveMatrix_vandermonde, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr waveNode_injective

theorem waveMatrix_isUnit (N : ℕ) [NeZero N] : IsUnit (waveMatrix N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (waveMatrix_det_ne_zero N))

end Q484.Smooth
