import Q484.Main.PositiveRank
import Q484.Stopping.ComplexRank
import Q484.Stopping.RationalIndex

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Filter Module

/-- The first coordinate of the sample gives a threshold independent
of the equations, their heights, and the choice of stage. -/
theorem stage_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Set ((Fin k → Letter ι) → ℤ),
      Metric.infDist (sample k τ U v) (equationSpace ℂ F : Set _) ≤
        ((2 : ℝ) ^ (n ^ 5))⁻¹ →
      0 < finrank ℤ (integralSolutions F) ∧
        finrank ℤ (integralSolutions F) ≤ Fintype.card (Fin k → Letter ι) := by
  have hpos : 0 < ‖τ‖ ^ k := pow_pos (norm_pos_iff.mpr hτ) _
  obtain ⟨N, hsmall⟩ := exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hsmall
  filter_upwards [eventually_ge_atTop N] with n hn
  intro F hc
  constructor
  · apply lt_of_lt_of_le _ (complex_rank_le_integral F)
    by_contra! hm
    have hbot : equationSpace ℂ F = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    have hpow : N ≤ n ^ 5 := hn.trans (Nat.le_self_pow (by decide) _)
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ) ^ N)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpow)
    simp only [one_div] at hinv
    have hnear := hc.trans_lt ((hinv.trans_lt hsmall).trans_le (sample_first k τ U v))
    obtain ⟨z, hz, hz'⟩ :=
      (Metric.infDist_lt_iff ⟨0, (equationSpace ℂ F).zero_mem⟩).mp hnear
    rw [hbot] at hz
    have hzero : z = 0 := by simpa using hz
    rw [hzero, dist_zero_right] at hz'
    exact (lt_irrefl _) hz'
  · rw [← rational_equation_rank]
    simpa using (equationSpace ℚ F).finrank_le

end Q484.Quant
