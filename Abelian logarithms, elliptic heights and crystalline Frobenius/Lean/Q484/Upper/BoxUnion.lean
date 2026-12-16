import Q484.Upper.BoxBad
namespace Q484.Upper
open Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
theorem boxUnion {n N : ℕ} [NeZero N] {R : ℝ}
    (perm : Equiv.Perm (FullGrid (Fin n) N))
    (bad chart : Finset (FullGrid (Fin n) N)) (keep : FullGrid (Fin n) N → Prop)
    (hb : bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hc : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hk : ∀ x ∉ chart, keep x)
    {Ω : Set (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ)} {η : ℝ}
    (hs : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ) :
    let omitSet := bad ∪ chart.map perm.toEmbedding
    omitSet.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    (∀ x ∉ omitSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ) ∧
    ∀ x, perm x ∉ omitSet → keep x := by
  intro omitSet
  refine ⟨?_,fun x hx => hs x (fun h => hx (Finset.mem_union_left _ h)),?_⟩
  · apply (Nat.mul_le_mul_right _ (Finset.card_union_le bad (chart.map perm.toEmbedding))).trans
    rw [Finset.card_map, add_mul, two_mul]
    exact Nat.add_le_add hb hc
  · intro x hx
    exact hk x (fun h => hx (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,h,rfl⟩)))
end Q484.Upper

