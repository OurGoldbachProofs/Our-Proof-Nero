import SymAverageLemma
import SymComponents
import SymDensityInfinite

open Filter Topology MeasureTheory
open scoped Classical
namespace SymPrime

/-- The one-based sequence of primes, the strict geometric-mean comparison,
and the strict arithmetic-mean comparison from the article. -/
theorem erdos_pomerance :
    density {k : ℕ | 0 < k ∧ ∀ i : ℕ, 0 < i → i < k →
      p (k-i) * p (k+i) < p k ^ 2} 0 ∧
    density {k : ℕ | 0 < k ∧ ∀ i : ℕ, 0 < i → i < k →
      2 * p k < p (k-i) + p (k+i)} 0 := by
  have good : {k : ℕ | 0 < k ∧ ∀ i : ℕ, 0 < i → i < k →
      p (k-i) * p (k+i) < p k ^ 2} = {k | goodPrime k} := by
    ext k
    simp only [Set.mem_setOf,goodPrime,productDifference,sub_pos]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    norm_cast
  have convex : {k : ℕ | 0 < k ∧ ∀ i : ℕ, 0 < i → i < k →
      2 * p k < p (k-i) + p (k+i)} = {k | midpointConvex k} := by
    ext k
    simp only [Set.mem_setOf,midpointConvex,sumDifference,sub_sub,sub_neg]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    norm_cast
  rw [good,convex]
  exact symmetric_primes

#print axioms erdos_pomerance
#print axioms oscillation
#print axioms alternation
#print axioms many_changes
#print axioms good_primes_infinite
#print axioms infinitely_many_no_changes
#print axioms rectangle_expectation
#print axioms Sym.Average.average_lemma
#print axioms avoid_components
#print axioms divergent_signs
#print axioms example433
end SymPrime
