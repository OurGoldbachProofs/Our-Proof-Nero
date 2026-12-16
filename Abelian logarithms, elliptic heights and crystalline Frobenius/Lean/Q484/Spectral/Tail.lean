import Mathlib

namespace Q484.Spectral

/-- Appendix B, the binomial estimate after the mean-square triangle inequality.
The common dimension factor can be restored by monotonicity. -/
theorem weighted_binomial_tail (n : ℕ) (ε l : ℝ) (hε : 0 ≤ ε) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      (n.choose j : ℝ) * ε ^ j * (1 + ε) ^ (n - j)) ≤
      ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n := by
  have two : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ((2 : ℝ) ^ (-l)) ^ n *
          ((2 * ε) ^ j * (1 + ε) ^ (n - j) * (n.choose j : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have threshold := (Finset.mem_filter.mp hj).2
      have tilt : 1 ≤ ((2 : ℝ) ^ (-l)) ^ n * 2 ^ j := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul two.le, ← Real.rpow_add two]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      calc
        _ ≤ (((2 : ℝ) ^ (-l)) ^ n * 2 ^ j) *
            ((n.choose j : ℝ) * ε ^ j * (1 + ε) ^ (n - j)) :=
          le_mul_of_one_le_left (by positivity) tilt
        _ = _ := by rw [mul_pow (2 : ℝ) ε]; ring
    _ ≤ ∑ j ∈ Finset.range (n + 1), ((2 : ℝ) ^ (-l)) ^ n *
          ((2 * ε) ^ j * (1 + ε) ^ (n - j) * (n.choose j : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intros; positivity
    _ = _ := by
      rw [← Finset.mul_sum, ← add_pow, ← mul_pow]
      rw [show 2 * ε + (1 + ε) = 1 + 3 * ε by ring]

end Q484.Spectral
