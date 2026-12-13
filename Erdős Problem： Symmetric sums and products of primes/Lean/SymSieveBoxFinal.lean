import SymSieveBoxEndpoints
import SymSieveBox
open Finset Filter
namespace SymPrime.Sieve

theorem box_final {r : ℕ} (hr : 0 < r) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Fin r → ℝ, ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop,
      (∑ h ∈ (Fintype.piFinset (fun i => Ico (lo N (x i) t) (hi N (x i) t))).filter
        (fun h => StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ)), boxWeight C h) ≤
      D * t ^ r * (Real.log N) ^ r := by
  obtain ⟨D,hD,upper⟩ := box_sum r C hC.le
  exact ⟨D * 5^r, by positivity, fun x t ht => box_endpoints hr x t ht hD.le upper⟩

#print axioms box_final
end SymPrime.Sieve

