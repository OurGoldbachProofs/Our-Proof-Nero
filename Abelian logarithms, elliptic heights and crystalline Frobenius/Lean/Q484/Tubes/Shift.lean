import Mathlib

namespace Q484.Tubes

lemma shift_count {G : Type*} {d N : ℕ} (hN : 0 < N)
    (s : Finset G) {V : ℝ}
    (h : (s.card : ℝ) / (N : ℝ)^d ≤ V) :
    s.card ≤ ⌊V * (N : ℝ)^d⌋₊ :=
  Nat.le_floor ((div_le_iff₀ (by positivity : 0 < (N : ℝ)^d)).mp h)

/-- A union over conjugates, sections and factors requires no independence. -/
lemma shift_union {G ι : Type*} [DecidableEq G] {d N : ℕ} (hN : 0 < N)
    (s : Finset ι) (bad : ι → Finset G) (V : ι → ℝ)
    (h : ∀ i ∈ s, ((bad i).card : ℝ) / (N : ℝ)^d ≤ V i) :
    (s.biUnion bad).card ≤ ⌊(∑ i ∈ s, V i) * (N : ℝ)^d⌋₊ := by
  apply shift_count hN
  calc
    _ ≤ ((∑ i ∈ s, (bad i).card : ℕ) : ℝ) / (N : ℝ)^d := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_biUnion_le : (s.biUnion bad).card ≤ ∑ i ∈ s, (bad i).card)
    _ ≤ _ := by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum h

end Q484.Tubes
