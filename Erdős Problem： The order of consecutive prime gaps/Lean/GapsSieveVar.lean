import GapsSieveVarWeak
import GapsSieveVarInt
import GapsSieveVarCombine
import GapsSieveVarTail
open Filter
namespace Gaps.Sieve

theorem var_estimates :
    ∀ᶠ K : ℕ in atTop, ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C → VarEstimates K N W := by
  apply estimates_from_integrals _ varInt1 varInt2 varInt3 varInt4
  intro s C ε hs he f hf
  exact weightedMass_asymp hs he hf

#print axioms var_estimates
#print axioms VarEstimates.concentrated
end Gaps.Sieve
