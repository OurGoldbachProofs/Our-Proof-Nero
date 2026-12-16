import Q484.Readout.OrbitSeriesLetter

namespace Q484.Readout
open MvPolynomial

/-- A direct trace approximation can use a constant denominator in the
chart-letter estimate. The size of the remainder is unchanged. -/
theorem directChartError {η K : ℝ} (hη : 0 < η) (M : ℕ) (f p : ℂ)
    (h : ‖p - f‖ ≤ K * (1 / 2 : ℝ)^M) :
    let q : ℂ := ((4 * η : ℝ) : ℂ)
    let u := (f - p) * q ^ M
    4 * η ≤ ‖q‖ ∧ ‖u‖ ≤ K * (2 * η)^M ∧ p = (f * q ^ M - u) / q ^ M := by
  intro q u
  have hq : ‖q‖ = 4 * η := by
    simp [q, abs_of_pos hη]
  have hn : q ≠ 0 := norm_pos_iff.mp (by rw [hq]; positivity)
  refine ⟨le_of_eq hq.symm, ?_, ?_⟩
  · dsimp only [u]
    rw [norm_mul, norm_pow, hq, norm_sub_rev]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4 * η)^M)).trans_eq ?_
    rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (4 * η) = 2 * η by ring]
  · dsimp only [u]
    apply (eq_div_iff (pow_ne_zero M hn)).mpr
    ring

end Q484.Readout
