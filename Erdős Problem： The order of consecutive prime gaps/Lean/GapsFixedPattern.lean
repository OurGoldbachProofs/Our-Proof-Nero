import Mathlib
namespace Gaps.Fixed

def orient {n : ℕ} (rev : Bool) (i : Fin n) := if rev then i.rev else i

def Pattern {k : ℕ} (rev dec : Bool) (p : Fin k) (π : Equiv.Perm (Fin k)) : Prop :=
  (∀ i, i ≠ p → π (orient rev i) < π (orient rev p)) ∧
  (∀ i j : Fin k, i < p → p < j → π (orient rev j) < π (orient rev i)) ∧
  (∀ i j : Fin k, i < j → j < p →
    (if dec then π (orient rev j) < π (orient rev i) else π (orient rev i) < π (orient rev j)))
end Gaps.Fixed
