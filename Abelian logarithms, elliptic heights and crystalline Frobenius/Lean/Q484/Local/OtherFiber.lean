import Mathlib

namespace Q484.Local
open Finset
open scoped Classical

theorem otherFiber {J P I A L : Type} [Fintype J] [Fintype P] [AddCommGroup I]
    (recv : Finset L) (g : ℕ) (embed : (J → A) ↪ I) (f : P → J → A)
    (factor : L → I → J → Prop)
    (h : ∀ v ∉ recv, ∀ (x : I) (j : J) (K : Finset P), K.card = g+1 →
      ∃ i ∈ K, factor v (x + embed (f i)) j) :
    ∀ v ∉ recv, ∀ x : I,
      (univ.filter fun i => ¬ ∀ j, factor v (x + embed (f i)) j).card ≤
        Fintype.card J * g := by
  intro v hv x
  let failures := fun j => univ.filter fun i => ¬ factor v (x + embed (f i)) j
  have bound (j : J) : (failures j).card ≤ g := by
    by_contra! hlarge
    obtain ⟨K, hK, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlarge)
    obtain ⟨i, hi, hgood⟩ := h v hv x j K hcard
    exact (mem_filter.mp (hK hi)).2 hgood
  have cover : (univ.filter fun i => ¬ ∀ j, factor v (x + embed (f i)) j) ⊆
      univ.biUnion failures := by
    intro i hi
    obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun j _ => bound j)).trans (by simp)

end Q484.Local
