import Mathlib
open Filter Topology
namespace GapsApp
open scoped Classical in
def Dense (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε) * n ≤ ((Finset.range n).filter P).card

def pattern (D : ℕ → ℕ) (k n : ℕ) : Fin k → Fin k → Prop :=
  fun i j => D (n+i.val) < D (n+j.val)

def good (D : ℕ → ℕ) (k n : ℕ) :=
  Function.Injective (fun i : Fin k => D (n+i.val))

def occurs (D : ℕ → ℕ) (k : ℕ) :=
  {p : Fin k → Fin k → Prop | ∃ n, good D k n ∧ pattern D k n = p}

def recurrent (D : ℕ → ℕ) (k : ℕ) :=
  {p : Fin k → Fin k → Prop | ∃ᶠ n in atTop, good D k n ∧ pattern D k n = p}

def Growth (D : ℕ → ℕ) : Prop :=
  (∀ n, 0 < D n) ∧ ∃ a : ℕ → ℤ, (∀ n, a (n+1) = a n + D n) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n)) atTop (𝓝 1)

end GapsApp
