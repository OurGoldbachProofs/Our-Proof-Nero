import HistoryClear
import HistoryCCC

namespace E949.External
open scoped Classical
variable {ι α I : Type} [LinearOrder α] [OrderBot α]
    {K : Data ι α} {R : Set ι} {P : I → Piece ι}

/-- The strong unboundedness assumption on nonempty disjoint finite blocks. -/
def Strong (K : Data ι α) : Prop :=
  ∀ {J : Type} (W : Set J), ¬ W.Countable → ∀ A : J → Set ι,
    (∀ i ∈ W, (A i).Finite) → (∀ i ∈ W, (A i).Nonempty) →
    (∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (A i) (A j)) →
    ∀ δ : α, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ ∀ x ∈ A i, ∀ y ∈ A j, δ ≤ K.pair x y

theorem high_pair (strong : Strong K) (fin : R.Finite)
    (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = R)
    (W : Set I) (big : ¬ W.Countable) :
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ High K (P i) (P j) := by
  let A := fun i => (P i).coords \ R
  have dis : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (A i) (A j) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (by rw [← delta i j ne]; exact ⟨hx.1,hy.1⟩)
  have left : ∀ i j, i ≠ j → (P i).coords \ (P j).coords ⊆ A i := by
    intro i j ne x hx
    exact ⟨hx.1,fun h => hx.2 ((show x ∈ (P i).coords ∩ (P j).coords by
      rwa [delta i j ne]).2)⟩
  by_cases nonempty : ∀ i ∈ W, (A i).Nonempty
  · obtain ⟨i,hi,j,hj,ne,rank⟩ := strong W big A
      (fun i _ => (P i).finite.subset Set.sdiff_subset) nonempty dis (fin.toFinset.sup K.ht)
    refine ⟨i,hi,j,hj,ne,?_⟩
    intro x hx y hy k hk
    rw [delta i j ne] at hk
    exact le_trans (Finset.le_sup (f := K.ht) (fin.mem_toFinset.mpr hk))
      (rank _ (left i j ne hx) _ (left j i ne.symm hy))
  · push Not at nonempty
    obtain ⟨i,hi,empty⟩ := nonempty
    have other : ∃ j ∈ W, i ≠ j := by
      by_contra! h
      exact big ((Set.countable_singleton i).mono (fun j hj => (h j hj).symm))
    obtain ⟨j,hj,ne⟩ := other
    exact ⟨i,hi,j,hj,ne,fun x hx => False.elim ((show x ∉ A i by rw [empty]; simp) (left i j ne hx))⟩

theorem delta_ccc (strong : Strong K)
    (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (large : ¬ Countable I) (valid : ∀ i, Valid K (P i)) (fin : R.Finite)
    (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = R) :
    ∃ i j, i ≠ j ∧ Compatible K (P i) (P j) := by
  apply compatible_delta large P valid R fin delta
  intro W big
  have remain : ¬ (W \ dirty K R P).Countable := by
    intro h
    apply big
    apply (h.union (countable_dirty fin small delta)).mono
    intro i hi
    by_cases bad : i ∈ dirty K R P
    · exact Or.inr bad
    · exact Or.inl ⟨hi,bad⟩
  obtain ⟨i,hi,j,hj,ne,high⟩ := high_pair strong fin delta _ remain
  exact ⟨i,hi.1,j,hj.1,ne,clear_of_clean delta ne hi.2 hj.2,high⟩

#print axioms delta_ccc
end E949.External

