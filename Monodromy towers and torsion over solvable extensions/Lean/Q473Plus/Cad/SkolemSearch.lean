import Q473Plus.Cad.SkolemCompact
import Q473Plus.Cad.SkolemTable
import Q473Plus.Effect.Search

namespace Q473Plus.Cad.Skolem
variable {α : Type} [DecidableEq α]

theorem terminates (c : ℕ → Formula α)
    (h : ¬ ∃ v, ∀ i, Formula.eval v (c i) = true) :
    ∃ n, test c n = true := by
  obtain ⟨n, hn⟩ := finite_refutation c h
  exact ⟨n, (test_spec c n).mpr hn⟩

def search (c : ℕ → Formula α)
    (h : ¬ ∃ v, ∀ i, Formula.eval v (c i) = true) : ℕ :=
  (Q473Plus.Effect.scan (test c) (terminates c h) 0 (Nat.zero_le _)).val

theorem search_spec (c : ℕ → Formula α)
    (h : ¬ ∃ v, ∀ i, Formula.eval v (c i) = true) :
    ¬ ∃ v, ∀ i < search c h, Formula.eval v (c i) = true :=
  (test_spec c _).mp
    (Q473Plus.Effect.scan (test c) (terminates c h) 0 (Nat.zero_le _)).property.1

theorem search_min (c : ℕ → Formula α)
    (h : ¬ ∃ v, ∀ i, Formula.eval v (c i) = true) (n : ℕ)
    (hn : ¬ ∃ v, ∀ i < n, Formula.eval v (c i) = true) :
    search c h ≤ n := by
  unfold search
  rw [(Q473Plus.Effect.scan (test c) (terminates c h) 0 (Nat.zero_le _)).property.2]
  exact Nat.find_min' (terminates c h) ((test_spec c n).mpr hn)

end Q473Plus.Cad.Skolem

