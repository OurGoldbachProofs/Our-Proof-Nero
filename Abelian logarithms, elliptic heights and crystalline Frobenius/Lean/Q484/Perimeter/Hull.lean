import Mathlib

namespace Q484.Perimeter

variable (δ : Set (ℝ × ℝ) → ℝ)
  (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → δ s ≤ δ t)
  (ins : ∀ {s : Set (ℝ × ℝ)} {a b x}, s.Finite → a ∈ s → b ∈ s →
    x ∈ segment ℝ a b → δ (insert x s) = δ s)

include mono ins

-- A point costs zero in every finite enlargement of the original set.
-- This stronger property is preserved by taking segments.
theorem hull_insert {t : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ t) :
    ∀ {u : Set (ℝ × ℝ)}, u.Finite → t ⊆ u → δ (insert x u) = δ u := by
  let C : Set (ℝ × ℝ) := {p | ∀ {u : Set (ℝ × ℝ)}, u.Finite → t ⊆ u →
    δ (insert p u) = δ u}
  have ht : t ⊆ C := by
    intro p hp u _ htu
    rw [Set.insert_eq_of_mem (htu hp)]
  have hc : Convex ℝ C := by
    intro a ha b hb r q hr hq hsum u hu htu
    have hau : t ⊆ insert a u := htu.trans (Set.subset_insert _ _)
    have hab : δ (insert b (insert a u)) = δ u :=
      (hb (hu.insert a) hau).trans (ha hu htu)
    have hfin := (hu.insert a).insert b
    apply le_antisymm
    · have hseg : r • a + q • b ∈ segment ℝ a b := ⟨r, q, hr, hq, hsum, rfl⟩
      have he := ins hfin (Set.mem_insert_of_mem b (Set.mem_insert a u))
        (Set.mem_insert b _) hseg
      refine (mono (hu.insert (r • a + q • b)) (hfin.insert (r • a + q • b))
        ?_).trans (he.trans hab).le
      rintro z (rfl | hz)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
    · exact mono hu (hu.insert _) (Set.subset_insert _ _)
  intro u hu htu
  exact convexHull_min ht hc hx hu htu

theorem hull_mono {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ht : t.Finite)
    (h : s ⊆ convexHull ℝ t) : δ s ≤ δ t := by
  have he : δ (s ∪ t) = δ t := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simp
    | @insert p s _ hf ih =>
      rw [Set.insert_union]
      exact (hull_insert δ mono ins (h (Set.mem_insert p s)) (hf.union ht)
        Set.subset_union_right).trans (ih ((Set.subset_insert p s).trans h))
  exact (mono hs (hs.union ht) Set.subset_union_left).trans he.le

theorem hull_invariant {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ht : t.Finite)
    (h : convexHull ℝ s = convexHull ℝ t) : δ s = δ t := by
  apply le_antisymm
  · apply hull_mono δ mono ins hs ht
    rw [← h]
    exact subset_convexHull ℝ s
  · apply hull_mono δ mono ins ht hs
    rw [h]
    exact subset_convexHull ℝ t

end Q484.Perimeter
