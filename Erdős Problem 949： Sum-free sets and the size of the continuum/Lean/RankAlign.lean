import RankJoin

namespace E949.Ranked
noncomputable section
variable {R W α : Type} [Fintype R] [Fintype W] [LinearOrder α] [OrderBot α]
    (ht : (R ⊕ (W ⊕ W)) → α)
    (pairRank : (R ⊕ (W ⊕ W)) → (R ⊕ (W ⊕ W)) → α)

def aligned : Prop :=
  ∀ (a : R → ℚ) (b : W → ℚ) (j : R ⊕ (W ⊕ W)),
    rank ht pairRank (nz (join (a,b,0))) < ht j ↔
    rank ht pairRank (nz (join (a,0,b))) < ht j

theorem aligned_of_tables
    (same : ∀ i : W, ht (.inr (.inl i)) = ht (.inr (.inr i)))
    (root : ∀ (a : R → ℚ) (b : W → ℚ) (j : R),
      rank ht pairRank (nz (join (a,b,0))) < ht (.inl j) ↔
      rank ht pairRank (nz (join (a,0,b))) < ht (.inl j))
    (petal : ∀ (a : R → ℚ) (b : W → ℚ) (j : W),
      rank ht pairRank (nz (join (a,b,0))) < ht (.inr (.inl j)) ↔
      rank ht pairRank (nz (join (a,0,b))) < ht (.inr (.inr j))) :
    aligned ht pairRank := by
  rintro a b (j|j|j)
  · exact root a b j
  · simpa only [same j] using petal a b j
  · simpa only [same j] using petal a b j

theorem equal_height
    (same : ∀ i : W, ht (.inr (.inl i)) = ht (.inr (.inr i)))
    (a : R → ℚ) (b : W → ℚ) :
    height ht (join (a,b,0)) = height ht (join (a,0,b)) := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro (j|j|j) hj
    · have hn := mem_nz.mp hj
      exact Finset.le_sup (f := ht) (mem_nz.mpr hn)
    · rw [same j]
      have hn := mem_nz.mp hj
      exact Finset.le_sup (f := ht) (mem_nz.mpr hn)
    · exact ((mem_nz.mp hj) rfl).elim
  · apply Finset.sup_le
    rintro (j|j|j) hj
    · have hn := mem_nz.mp hj
      exact Finset.le_sup (f := ht) (mem_nz.mpr hn)
    · exact ((mem_nz.mp hj) rfl).elim
    · rw [← same j]
      have hn := mem_nz.mp hj
      exact Finset.le_sup (f := ht) (mem_nz.mpr hn)

#print axioms aligned_of_tables
#print axioms equal_height
end
end E949.Ranked

