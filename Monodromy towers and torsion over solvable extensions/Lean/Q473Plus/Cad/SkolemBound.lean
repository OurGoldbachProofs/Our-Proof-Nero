import Q473Plus.Cad.SkolemEnum
import Q473Plus.Cad.SkolemSearch

namespace Q473Plus.Cad.Skolem
open Q473Plus.Lie.Greenberg
variable {σ : Type} [Fintype σ] [Encodable σ]
variable (c : ℕ → Input σ → Clause)
variable (h : ¬ ∃ v, ∀ k u, Formula.eval v (c k u) = true)

include h in
theorem enumerated_unsat :
    ¬ ∃ v, ∀ i, Formula.eval v (enumerate c i) = true := by
  rintro ⟨v,hv⟩
  exact h ⟨v, (all_iff c v).mp hv⟩

def bound (h : ¬ ∃ v, ∀ k u, Formula.eval v (c k u) = true) : ℕ :=
  search (enumerate c) (enumerated_unsat c h)

theorem bound_spec :
    ¬ ∃ v, ∀ k < bound c h, ∀ u, Formula.eval v (c k u) = true := by
  rintro ⟨v,hv⟩
  exact search_spec (enumerate c) (enumerated_unsat c h)
    ⟨v, «prefix» c v (bound c h) hv⟩

end Q473Plus.Cad.Skolem

