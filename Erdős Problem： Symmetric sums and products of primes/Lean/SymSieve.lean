import SymSieveInjection
import SymSieveBoxFinal
import SymSieveTuples
open Finset Filter
namespace SymPrime
open Sieve

theorem finite_sieve : FiniteSieve := by
  intro r hr
  obtain ⟨K,C,hK,hC,upper⟩ := scaled_tuple r hr
  obtain ⟨D,hD,boxes⟩ := box_final hr C hC
  refine ⟨K*D,by positivity,?_⟩
  intro x t ht S good
  filter_upwards [eventually_gt_atTop 1,upper,boxes x t ht] with N hN large box
  obtain ⟨X,pX,sift⟩ := large
  have pos := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have comparison := mul_le_mul_of_nonneg_left box
    (show 0 ≤ K * N / (Real.log N)^r by positivity)
  rw [Finset.mul_sum] at comparison
  refine (sample_injection x t S good hN pX).trans
    ((Finset.sum_le_sum (fun h hh => sift h (Finset.mem_filter.mp hh).2)).trans (comparison.trans ?_))
  apply le_of_eq
  field_simp
#print axioms finite_sieve
end SymPrime
