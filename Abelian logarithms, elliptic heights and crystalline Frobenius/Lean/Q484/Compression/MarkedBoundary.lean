import Q484.Compression.MarkedGrid
import Q484.Compression.Faces

namespace Q484.Compression

variable {P η ι J : Type*} [Fintype P] [Fintype η] [DecidableEq η]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem marked_boundary (Q : η → Matrix P P ℂ) (n : ι → ℕ)
    (δ : η → J → ι → ℤ) (r : ℕ) (size : ℕ) (D : J → ι → ℕ)
    (hn : ∀ i, 0 < n i) (hδ : ∀ k j i, (δ k j i).natAbs ≤ D j i) :
    (∑ k, (∑ j, (paddedExceptions n (δ k j) r).card *
      ∏ _t ∈ Finset.univ.erase j, size) * (markedBlock (Q k) k).rank) ≤
    (∑ j, (Fintype.card (faceBox n) +
      r * ∑ i, D j i * Fintype.card (faceBox n) / n i) *
      ∏ _t ∈ Finset.univ.erase j, size) * Fintype.card (P × η) := by
  refine marked_cost Q _ _ ?_
  intro k
  refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
  refine (padded_face_count n (δ k j) r hn).trans (Nat.add_le_add le_rfl ?_)
  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_)
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (hδ k j i))

end Q484.Compression
