import Mathlib

open Set Filter

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G]

/-- Membership in the product H U, without any normality requirement. -/
def thickening (H U : Subgroup G) : Set G :=
  {x | ∃ y ∈ H, y⁻¹ * x ∈ U}

theorem thickening_inter (H : Subgroup G) (U : ℕ → Subgroup G)
    (hc : IsClosed (H : Set G)) (hu : ∀ j, IsClosed (U j : Set G))
    (hm : Antitone U) (hi : ∀ x, (∀ j, x ∈ U j) → x = 1) :
    (⋂ j, thickening H (U j)) = (H : Set G) := by
  ext x
  rw [mem_iInter]
  constructor
  · intro hx
    change ∀ j, ∃ y ∈ H, y⁻¹ * x ∈ U j at hx
    choose v hv hw using hx
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map v atTop)
    have hp : MapClusterPt y atTop v := hy
    have hmem : y ∈ H := hc.mem_of_mapClusterPt hp (Eventually.of_forall hv)
    have he : y⁻¹ * x = 1 := by
      apply hi
      intro j
      have hclosed : IsClosed {z : G | z⁻¹ * x ∈ U j} :=
        (hu j).preimage (continuous_inv.mul continuous_const)
      apply hclosed.mem_of_mapClusterPt hp
      exact eventually_atTop.2 ⟨j, fun k hk => hm hk (hw k)⟩
    rwa [← inv_mul_eq_one.mp he]
  · intro hx j
    exact ⟨x, hx, by rw [inv_mul_cancel]; exact (U j).one_mem⟩

/-- A decreasing tower eventually misses any closed obstruction disjoint
from its limit. The obstruction may combine several excluded sets. -/
theorem tower_avoid {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → Set X) (hc : ∀ j, IsClosed (T j)) (hm : Antitone T)
    (D : Set X) (hd : IsClosed D) (hi : ∀ x ∈ D, x ∉ ⋂ j, T j) :
    ∃ b, ∀ j ≥ b, ∀ x ∈ T j, x ∉ D := by
  by_contra! h
  choose n hn v hv hw using h
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map v atTop)
  have hp : MapClusterPt x atTop v := hx
  apply hi x (hd.mem_of_mapClusterPt hp (Eventually.of_forall hw))
  refine mem_iInter.mpr fun j => (hc j).mem_of_mapClusterPt hp ?_
  exact eventually_atTop.2 ⟨j, fun k hk => hm (hk.trans (hn k)) (hv k)⟩

theorem fixed_level (T : ℕ → Set G) (hc : ∀ j, IsClosed (T j))
    (hm : Antitone T) (H N S : Subgroup G) (hi : (⋂ j, T j) = (H : Set G))
    (hs : IsOpen (S : Set G)) (hh : H ≤ S)
    (hn : IsClosed ((N : Set G) \ (H : Set G))) :
    ∃ b, ∀ j ≥ b, T j ⊆ (S : Set G) ∧ (N : Set G) ∩ T j = (↑N : Set G) ∩ ↑H := by
  obtain ⟨b, hb⟩ := tower_avoid T hc hm _
    (hs.isClosed_compl.union hn) (by
      intro x hx hx'
      rw [hi] at hx'
      exact hx.elim (fun h => h (hh hx')) (fun h => h.2 hx'))
  refine ⟨b, fun j hj => ⟨?_, ?_⟩⟩
  · intro x hx
    by_contra h
    exact hb j hj x hx (Or.inl h)
  · ext x
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      by_contra h
      exact hb j hj x hy (Or.inr ⟨hx, h⟩)
    · rintro ⟨hx, hy⟩
      exact ⟨hx, iInter_subset T j (by rw [hi]; exact hy)⟩

end Q473Plus.Cad
