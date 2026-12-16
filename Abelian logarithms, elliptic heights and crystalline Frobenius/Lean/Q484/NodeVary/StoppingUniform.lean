import Mathlib

namespace Q484.NodeVary
open Filter

/-- A comparison available along each sequence of graphs gives a common
eventual threshold for all the graphs at a level. -/
theorem stopping_uniform {Z : ℕ → Type*} [∀ r, Nonempty (Z r)]
    (P : ∀ r, Z r → Prop)
    (h : ∀ z : ∀ r, Z r, ∀ᶠ r in atTop, P r (z r)) :
    ∀ᶠ r in atTop, ∀ z : Z r, P r z := by
  classical
  have test (r : ℕ) : ∃ z : Z r, P r z → ∀ w, P r w := by
    by_cases hp : ∀ w, P r w
    · exact ⟨Classical.arbitrary _, fun _ => hp⟩
    · obtain ⟨w,hw⟩ := not_forall.mp hp
      exact ⟨w,fun h => (hw h).elim⟩
  choose z hz using test
  exact (h z).mono hz

#print axioms stopping_uniform
end Q484.NodeVary
