import Q484.Compression.MarkedBoundary

namespace Q484.Compression
variable {P η ι J R L : Type*} [Fintype P] [Fintype η] [DecidableEq η]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem alphabet_boundary (n : ι → ℕ) (r size : ℕ) (D : J → ι → ℕ)
    (p₀ : η) (Z : R → Matrix (P × η) (P × η) ℂ)
    (Q : L → η → Matrix P P ℂ) (δ : L → η → J → ι → ℤ)
    (hn : ∀ i, 0 < n i) (l : R ⊕ L)
    (hδ : ∀ a, l = .inr a → ∀ k j i, (δ a k j i).natAbs ≤ D j i) :
    let indices := Sum.elim (fun _ : R => ({p₀} : Finset η)) (fun _ : L => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) (fun a k => markedBlock (Q a k) k)
    let shifts := Sum.elim (fun _ : R => fun _ : η => fun _ : J => (0 : ι → ℤ)) δ
    (∑ k ∈ indices l, (∑ j, (paddedExceptions n (shifts l k j) r).card *
      ∏ _t ∈ Finset.univ.erase j, size) * (passive l k).rank) ≤
    (∑ j, (Fintype.card (faceBox n) +
      r * ∑ i, D j i * Fintype.card (faceBox n) / n i) *
      ∏ _t ∈ Finset.univ.erase j, size) * Fintype.card (P × η) := by
  intro indices passive shifts
  cases l with
  | inr a => exact marked_boundary (Q a) n (δ a) r size D hn (hδ a rfl)
  | inl b =>
    simp only [indices, Sum.elim_inl, Finset.sum_singleton, passive, shifts]
    refine Nat.mul_le_mul ?_ (Z b).rank_le_card_width
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
    refine (padded_face_count n 0 r hn).trans (Nat.add_le_add le_rfl ?_)
    refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_)
    simp

end Q484.Compression
