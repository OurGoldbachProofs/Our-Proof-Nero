import Q484.Tubes.Strip
import Q484.Tubes.Shift

namespace Q484.Tubes

/-- A strip in the original label ordering and polar tests in translated
orderings on the same group. No disjointness is required. -/
theorem marked_bad_count {G ι : Type*} [DecidableEq G] {d N : ℕ}
    (hN : 0 < N) (e : G ≃ (Fin d → Fin N)) (δ : ℝ) (hδ : 0 ≤ δ)
    (strip : Finset G)
    (hs : ∀ i ∈ strip, ∃ k, (e i k).val / (N : ℝ) ≤ δ ∨
      1 - δ ≤ (e i k).val / (N : ℝ))
    (s : Finset ι) (bad : ι → Finset G) (V : ι → ℝ)
    (h : ∀ i ∈ s, ((bad i).card : ℝ) / (N : ℝ)^d ≤ V i) :
    (strip ∪ s.biUnion bad).card ≤
      ⌊(2 * d * (δ + 1 / (N : ℝ)) + ∑ i ∈ s, V i) * (N : ℝ)^d⌋₊ := by
  apply shift_count hN
  have hu : (strip ∪ s.biUnion bad).card ≤ strip.card + ∑ i ∈ s, (bad i).card :=
    (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le)
  refine (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hu)
    (by positivity : 0 ≤ (N : ℝ)^d)).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  exact add_le_add (archGrid_strip_fraction hN e δ hδ strip hs) (Finset.sum_le_sum h)

end Q484.Tubes

