import GapsIndexDensity
import GapsReduction
open Finset Filter
open scoped Classical
namespace Gaps.Sieve.Estimates
variable (h : Sieve.Estimates)
include h

theorem positive_index_density {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    0 < liminf (fun n : ℕ => (((range n).filter (Density.GoodIndex R π)).card : ℝ) / n) atTop := by
  obtain ⟨c,hc,many⟩ := h.density hR (show (0:ℝ) < 1 by norm_num)
  exact lt_of_lt_of_le (by positivity : 0 < c / 8) (Density.dyadic_index_density hc many π)

theorem three_fixed_indices {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    ∃ d : Fin 3 → ℕ, HasOrder d π ∧ Separated R d ∧
      {n : ℕ | d = fun i : Fin 3 =>
        Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val)}.Infinite := by
  obtain ⟨d,ord,sep,recurs⟩ := h.three_fixed hR π
  exact ⟨d,ord,sep,recurs_infinite_nth_iff.mp recurs⟩

#print axioms positive_index_density
#print axioms three_fixed_indices
end Gaps.Sieve.Estimates
