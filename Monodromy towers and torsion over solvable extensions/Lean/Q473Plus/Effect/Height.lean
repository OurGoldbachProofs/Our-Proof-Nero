import Mathlib

namespace Q473Plus.Effect

/-- On the complement of the auxiliary divisor the Veronese presentation
    supplies the estimate on the sum of the two heights. -/
theorem canonical_lower_bound {a H T K c : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (h : H + a * T ≤ a * (K + T) + c) :
    -c / a ≤ K := by
  rw [div_le_iff₀ ha]
  nlinarith

/-- The prescribed negative threshold is chosen before the exceptional
    locus is computed. All real bounds may be replaced by rational upper
    estimates in the strict inequality. -/
theorem exceptional_union {X : Type*} (aux exceptional : Set X)
    (rational : X → Prop) (H T K : X → ℝ) (a c disc threshold : ℝ)
    (ha : 0 < a) (hH : ∀ x, 0 ≤ H x)
    (presentation : ∀ x ∉ aux, H x + a * T x ≤ a * (K x + T x) + c)
    (threshold_lt : threshold < -c / (2 * a) - disc)
    (vojta : ∀ x ∉ exceptional, rational x →
      K x ≤ K x / 2 + disc + threshold) :
    {x | rational x} ⊆ aux ∪ exceptional := by
  intro x hx
  by_contra hn
  obtain ⟨h1,h2⟩ := not_or.mp hn
  have hl := canonical_lower_bound ha (hH x) (presentation x h1)
  have he : -c / (2 * a) = (-c / a) / 2 := by ring
  rw [he] at threshold_lt
  linarith [vojta x h2 hx]

end Q473Plus.Effect
