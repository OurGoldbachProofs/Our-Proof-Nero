import Mathlib

/-! Rank recursion for §6. Each iteration retains all lower ranks.
The two inputs supply the lists in the bounded-ratio and gluing cases. -/
namespace Q473Plus.Effect.LatticeRecursion

variable {α : Type*} [DecidableEq α]

def enumerate (boxes : ℕ → Finset α) (glue : α → α → Finset α) : ℕ → Finset α
  | 0 => boxes 0
  | n + 1 =>
    let prev := enumerate boxes glue n
    prev ∪ boxes (n + 1) ∪ prev.biUnion fun u => prev.biUnion (glue u)

theorem complete (boxes : ℕ → Finset α) (glue : α → α → Finset α)
    (rank : α → ℕ) (valid : α → Prop)
    (cases_of : ∀ x, valid x → x ∈ boxes (rank x) ∨
      ∃ u v, valid u ∧ valid v ∧ rank u < rank x ∧ rank v < rank x ∧ x ∈ glue u v)
    (n : ℕ) (x : α) (hx : valid x) (hle : rank x ≤ n) :
    x ∈ enumerate boxes glue n := by
  induction n generalizing x with
  | zero =>
    rw [enumerate]
    rcases cases_of x hx with h | ⟨u, _, _, _, hu, _⟩
    · rwa [show rank x = 0 by omega] at h
    · omega
  | succ n ih =>
    rw [enumerate]
    by_cases h : rank x ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih x hx h))
    rcases cases_of x hx with hbox | ⟨u, v, hu, hv, hru, hrv, hglue⟩
    · rw [show rank x = n + 1 by omega] at hbox
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hbox)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, ih u hu (by omega),
        Finset.mem_biUnion.mpr ⟨v, ih v hv (by omega), hglue⟩⟩)

end Q473Plus.Effect.LatticeRecursion
