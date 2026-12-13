import GapsSieveVarConc
import GapsSieveVarAPI
open Finset
namespace Gaps.Sieve

theorem VarEstimates.concentrated {K W N : ℕ} (h : VarEstimates K N W) {n : ℕ} (hn : n ≤ K) :
    (99/100:ℝ) * (varD W N K)^n ≤
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => support W ⌊(N:ℝ)^((1:ℝ)/20)⌋₊),
        if ∑ i, Real.log (x i) / Real.log N ≤ 1/40 then
          ∏ i, ((x i).totient:ℝ)⁻¹ * varG K (Real.log (x i) / Real.log N)^2
        else 0 := by
  apply concentration (support W ⌊(N:ℝ)^((1:ℝ)/20)⌋₊) (fun d => (d.totient:ℝ)⁻¹ * varG K (Real.log d / Real.log N)^2)
      (fun d => Real.log d / Real.log N) n (fun _ _ => by positivity) h.posD
  · refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ K) ?_) ?_
    · exact sum_nonneg fun d _ => mul_nonneg (by positivity)
        (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    · simpa only [weightedMass, varD, mul_assoc] using h.mean
  · refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ K) ?_) ?_
    · exact sum_nonneg fun d _ => by positivity
    · simpa only [weightedMass, varD, mul_assoc] using h.second
#print axioms VarEstimates.concentrated
end Gaps.Sieve
