import Q484.Perimeter.Expansion
import Q484.Perimeter.Rhombus

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral

/-- Insert the target sites, then discard redundant sites without changing
the convex hull. -/
theorem expansion_of_hull
    (exp : ∀ {s : Set (ℝ × ℝ)} {x : ℝ × ℝ}, s.Finite → s.Nonempty →
      Expansion s (insert x s))
    {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ns : s.Nonempty) (ht : t.Finite)
    (nt : t.Nonempty) (h : s ⊆ convexHull ℝ t) : Expansion s t := by
  have aux : ∀ u : Set (ℝ × ℝ), u.Finite → Expansion s (u ∪ s) := by
    intro u hu
    induction u, hu using Set.Finite.induction_on with
    | empty =>
      rw [Set.empty_union]
      exact .same hs ns hs ns rfl
    | @insert p u _ hf ih =>
      rw [Set.insert_union]
      exact ih.trans (exp (hf.union hs) (ns.mono Set.subset_union_right))
  refine (aux t ht).trans (.same (ht.union hs) (nt.mono Set.subset_union_left) ht nt ?_)
  apply le_antisymm
  · exact convexHull_min (Set.union_subset (subset_convexHull ℝ t) h) (convex_convexHull ℝ t)
  · exact convexHull_mono Set.subset_union_left

/-- The one-point geometric expansion and the finite spectral comparisons
determine the price on all finite nonempty sets. -/
theorem price_eq_perimeter (price : Set (ℝ × ℝ) → ℝ)
    (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → price s ≤ price t)
    (tri : ∀ a b x, 2 * price {a,b,x} ≤
      cartesianLength a b + cartesianLength a x + cartesianLength b x)
    (inc : ∀ {s : Set (ℝ × ℝ)} {a b x}, s.Finite → a ∈ s → b ∈ s →
      price (insert x s) - price s ≤ price {a,b,x} - cartesianLength a b)
    (pair : ∀ a b, price {a,b} = cartesianLength a b)
    (exp : ∀ {s : Set (ℝ × ℝ)} {x : ℝ × ℝ}, s.Finite → s.Nonempty →
      Expansion s (insert x s))
    {s : Set (ℝ × ℝ)} (hs : s.Finite) (ns : s.Nonempty) : price s = δ s := by
  have deficit : ∀ {u v : Set (ℝ × ℝ)}, u.Finite → u.Nonempty → v.Finite → v.Nonempty →
      u ⊆ convexHull ℝ v → δ u - price u ≤ δ v - price v := by
    intro u v hu nu hv nv h
    exact Expansion.deficit mono tri inc (expansion_of_hull exp hu nu hv nv h)
  apply le_antisymm
  · obtain ⟨a,ha⟩ := ns
    have h := deficit (Set.finite_singleton a) (Set.singleton_nonempty a) hs ⟨a,ha⟩
      (Set.singleton_subset_iff.mpr (subset_convexHull ℝ s ha))
    have hp : price {a} = cartesianLength a a := by simpa using pair a a
    have hd : δ {a} = (cartesianLength a a + cartesianLength a a)/2 := by
      simpa using δ_pair a a
    linarith only [h,hp,hd]
  · apply sub_nonpos.mp
    refine rhombus_bound price deficit ?_ hs ns
    intro u a b hu ha hb
    rw [← pair]
    refine mono (s := {a,b}) (by simp) hu ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb

end Q484.Perimeter


