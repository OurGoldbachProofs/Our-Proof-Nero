import SymStationaryMoments
import SymStationarySample
open MeasureTheory Filter
open scoped ENNReal Classical
namespace SymPrime

theorem empirical_moment (j : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, (∫⁻ ω, ENNReal.ofReal |ω j| ∂(empirical n : Measure Ω)) ≤ C := by
  obtain ⟨C,_,bound⟩ := sample_moment j
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun n => ?_⟩
  by_cases h : 0 < n
  · rw [empirical_eq h,sampleMeasure,lintegral_smul_measure,lintegral_finsetSum_measure]
    simp only [lintegral_dirac]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    have le : ENNReal.ofReal (∑ k ∈ Finset.Ico n (2*n), |sample n k j|) ≤
        ENNReal.ofReal ((n:ℝ)*C) := ENNReal.ofReal_le_ofReal (bound n)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast] at le
    exact (mul_le_mul_of_nonneg_left le (show 0 ≤ (n:ℝ≥0∞)⁻¹ from bot_le)).trans (by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by simp),one_mul])
  · have hn : n = 0 := by omega
    subst n
    simp [empirical,sample]

#print axioms empirical_moment
end SymPrime

