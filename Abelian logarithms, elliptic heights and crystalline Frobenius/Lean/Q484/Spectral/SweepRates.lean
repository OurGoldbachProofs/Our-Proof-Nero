import Q484.Spectral.SweepNegligible

namespace Q484.Spectral
open Filter Real

/-- Divisibility rate in Appendix B, with the ceiling taken in ℕ. -/
theorem sweep_ceil_rate (r : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R : ℕ => (⌈c * (R : ℝ) ^ (r+3)⌉₊ : ℝ) / (R : ℝ) ^ (r+2))
      atTop atTop := by
  refine tendsto_atTop.2 fun y => ?_
  have ht : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (y / c))]
    with R hR hy
  have hp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  refine le_trans ?_ (Nat.le_ceil (c * (R : ℝ) ^ (r+3)))
  rw [pow_succ _ (r+2)]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hy) (pow_pos hp (r+2)).le).trans
    (le_of_eq (by ring))

/-- ATG 7.1 denominator condition in base two. -/
theorem sweep_denominator_log₂ (r b : ℕ) :
    Tendsto (fun R : ℕ =>
      (log (2 + (b : ℝ) * R ^ (r+3)) / log 2) / (R : ℝ) ^ (r+2))
      atTop (nhds 0) := by
  have h := (sweep_denominator_negligible r b).div_const (log 2)
  rw [zero_div] at h
  exact h.congr' (Eventually.of_forall fun R => div_right_comm _ _ _)

/-- Both growth conditions use n = R^(r+3) and N = R^(r+2). -/
theorem sweep_rates (r b q : ℕ) (u : ℝ) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    Tendsto (fun R : ℕ =>
      (⌈(u * q - (1 - u) * b) * (R : ℝ) ^ (r+3)⌉₊ : ℝ) / (R : ℝ) ^ (r+2))
        atTop atTop ∧
    Tendsto (fun R : ℕ =>
      (log (2 + (b : ℝ) * R ^ (r+3)) / log 2) / (R : ℝ) ^ (r+2))
        atTop (nhds 0) := by
  refine ⟨sweep_ceil_rate r _ ?_, sweep_denominator_log₂ r b⟩
  have h := (div_lt_iff₀ (by positivity : 0 < (b : ℝ) + q)).mp hu
  linarith

end Q484.Spectral
