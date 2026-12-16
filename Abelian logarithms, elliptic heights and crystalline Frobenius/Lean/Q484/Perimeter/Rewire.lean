import Q484.Perimeter.Expansion

namespace Q484.Perimeter

private theorem redundantVertex {s : Set (ℝ × ℝ)} {x a b : ℝ × ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ (insert x s) = convexHull ℝ s := by
  obtain ⟨u,v,hu,hv,hsum,rfl⟩ := hx
  have hi := subset_convexHull ℝ s
  apply le_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ s)
    rintro y (rfl | hy)
    · exact convex_convexHull ℝ s (hi ha) (hi hb) hu hv hsum
    · exact hi hy
  · exact convexHull_mono (Set.subset_insert _ _)

/-- Remove a redundant old site for the recursive step, then absorb the
intermediate vertex into the segment from the new site to an old one. -/
theorem rewire {s : Set (ℝ × ℝ)} {x z a p q : ℝ × ℝ}
    (hs : s.Finite) (ha : a ∈ s) (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (hz : z ∈ segment ℝ x a) (hpz : p ∈ segment ℝ z q)
    (fan : Expansion s (insert z s))
    (recStep : Expansion (insert z (s \ {p})) (insert x (insert z (s \ {p})))) :
    Expansion s (insert x s) := by
  let t := insert z (s \ {p})
  have ht : t.Finite := (hs.subset (show s \ {p} ⊆ s from fun _ h => h.1)).insert z
  have hzt : z ∈ t := Set.mem_insert _ _
  have hqt : q ∈ t := Set.mem_insert_of_mem _ ⟨hq, hpq.symm⟩
  have restore : insert p t = insert z s := by
    ext y
    by_cases hy : y = p
    · subst y
      simp [t,hp]
    · simp [t,hy]
  have first : convexHull ℝ (insert z s) = convexHull ℝ t := by
    rw [← restore]
    exact redundantVertex hzt hqt hpz
  have last : convexHull ℝ (insert x t) = convexHull ℝ (insert x s) := by
    have he := redundantVertex (Set.mem_insert_of_mem x hzt)
      (Set.mem_insert_of_mem x hqt) hpz
    have swap (u v : ℝ × ℝ) (w : Set (ℝ × ℝ)) : insert u (insert v w) = insert v (insert u w) := by
      ext y
      simp only [Set.mem_insert_iff]
      tauto
    rw [swap p x, restore, swap x z] at he
    exact he.symm.trans (redundantVertex (Set.mem_insert x s)
      (Set.mem_insert_of_mem x ha) hz)
  exact fan.trans ((Expansion.same (hs.insert z) (Set.insert_nonempty _ _) ht
    ⟨z,hzt⟩ first).trans (recStep.trans (.same (ht.insert x) (Set.insert_nonempty _ _)
      (hs.insert x) (Set.insert_nonempty _ _) last)))

end Q484.Perimeter

