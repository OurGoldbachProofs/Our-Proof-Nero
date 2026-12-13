import GapsSieveBridge
import GapsSieve
import GapsIndexReduction
import GapsExamples
namespace Gaps

theorem sieve_from_bv (h : BombieriVinogradov) : Sieve.Estimates :=
  Sieve.class_estimates h @Sieve.sieve_moments_for

#print axioms sieve_from_bv
#print axioms GapsApp.comparison_perm
#print axioms GapsApp.strengthened_perm
end Gaps
