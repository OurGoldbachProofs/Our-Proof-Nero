import Mathlib

namespace Q484.Arch

/- Local frame of a section on the locus where the cutoff is one.
The error is the correction solving the inhomogeneous equation. -/
theorem section_division_error (f h u : ℂ) (M : ℕ) {η C : ℝ}
    (hη : 0 < η) (hh : 4 * η ≤ ‖h‖)
    (hu : ‖u‖ ≤ C * (2 * η) ^ M) :
    ‖(f * h ^ M - u) / h ^ M - f‖ ≤ C * (1 / 2 : ℝ) ^ M := by
  have hp : 0 < ‖h‖ := lt_of_lt_of_le (by positivity) hh
  have hn : h ≠ 0 := norm_pos_iff.mp hp
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg u).trans hu) (by positivity : 0 < (2 * η) ^ M)
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero M hn),
    sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, norm_pow]
  rw [div_le_iff₀ (pow_pos hp M), mul_assoc, ← mul_pow]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hh]) M) hc)

/-- On the transition annulus the derivative costs one inverse width.
The bounds on the correction are separated into the solution estimate
and the submean estimate to keep their geometric inputs visible. -/
theorem section_local_error (f h u : ℂ) (M g : ℕ)
    {η derivativeNorm solutionNorm growth cutoffConst solveConst meanConst : ℝ}
    (hη : 0 < η) (hh : 4 * η ≤ ‖h‖)
    (hsolve : 0 ≤ solveConst) (hmean : 0 ≤ meanConst)
    (hd : derivativeNorm ≤ cutoffConst * η⁻¹ * (2 * η) ^ M * growth)
    (hs : solutionNorm ≤ solveConst * derivativeNorm)
    (hm : ‖u‖ ≤ meanConst * (M : ℝ) ^ g * solutionNorm) :
    ‖(f * h ^ M - u) / h ^ M - f‖ ≤
      (meanConst * solveConst * cutoffConst * (M : ℝ) ^ g * η⁻¹ * growth) *
      (1 / 2 : ℝ) ^ M := by
  apply section_division_error f h u M hη hh
  refine (hm.trans (mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left hd hsolve)) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem section_sup_norm (cutoff f h u : ℂ) (M : ℕ) {growth correction : ℝ}
    (hc : ‖cutoff‖ ≤ 1) (hf : ‖f‖ ≤ growth)
    (hh : ‖h‖ ≤ 1) (hu : ‖u‖ ≤ correction) :
    ‖cutoff * f * h ^ M - u‖ ≤ growth + correction := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ hu)
  rw [norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ 1 * ‖f‖ * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      (pow_le_one₀ (norm_nonneg _) hh) (by positivity) (by positivity)
    _ ≤ _ := by simpa using hf

end Q484.Arch
