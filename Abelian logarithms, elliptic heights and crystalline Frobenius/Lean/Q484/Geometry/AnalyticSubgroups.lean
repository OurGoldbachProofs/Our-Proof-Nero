import Q484.Geometry.CompactPieces

namespace Q484.Geometry
open Filter Topology
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [Zero V] [TopologicalSpace V]

theorem positive_cover_of_compact (i : G →+ H)
    (compact : ∀ x : G, ∃ B : AddSubgroup H, IsCompact (B : Set H) ∧ i x ∈ B)
    (B : AddSubgroup H) (ho : IsOpen (B : Set H)) (x : G) :
    ∃ n : ℕ, 0 < n ∧ n • i x ∈ B := by
  obtain ⟨D,hd,hx⟩ := compact x
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  exact compact_image_positive_multiple D.subtype continuous_subtype_val
    B ho (i x) ⟨⟨i x,hx⟩,rfl⟩

omit [IsTopologicalAddGroup H] in
theorem small_analytic_subgroups_cover (i : G →+ H) (t : G → V) (coord : H → V)
    (ht : ∀ x, coord (i x) = t x) (hc : ContinuousAt coord 0) (hz : coord 0 = 0)
    (basis : ∀ W ∈ 𝓝 (0 : H), ∃ B : AddSubgroup H, IsOpen (B : Set H) ∧ (B : Set H) ⊆ W)
    (cover : ∀ B : AddSubgroup H, IsOpen (B : Set H) → ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • i x ∈ B)
    (F : V × V → V)
    (law : ∀ᶠ z : H × H in 𝓝 0, coord (z.1 + z.2) = F (coord z.1, coord z.2)) :
    ∀ W ∈ 𝓝 (0 : V), ∃ U : AddSubgroup G,
      (∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) ∧
      (∀ x ∈ U, t x ∈ W) ∧ (∀ x ∈ U, ∀ y ∈ U, t (x+y) = F (t x,t y)) := by
  intro W hw
  have htt : Tendsto coord (𝓝 0) (𝓝 0) := hz ▸ hc.tendsto
  change ∀ᶠ z : H × H in 𝓝 ((0 : H), (0 : H)), _ at law
  rw [nhds_prod_eq] at law
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := Filter.mem_prod_iff.mp law
  obtain ⟨B,ho,hB⟩ := basis _ (inter_mem (htt hw) (inter_mem hP hQ))
  refine ⟨B.comap i, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n,hn,hmem⟩ := cover B ho x
    refine ⟨n,hn,?_⟩
    change i (n • x) ∈ B
    rwa [map_nsmul]
  · intro x hx
    rw [← ht]
    exact (hB (show i x ∈ B from hx)).1
  · intro x hx y hy
    rw [← ht, ← ht, ← ht, map_add]
    exact hPQ (show (i x, i y) ∈ P ×ˢ Q from
      ⟨(hB (show i x ∈ B from hx)).2.1, (hB (show i y ∈ B from hy)).2.2⟩)

theorem small_analytic_subgroups (i : G →+ H) (t : G → V) (coord : H → V)
    (ht : ∀ x, coord (i x) = t x) (hc : ContinuousAt coord 0) (hz : coord 0 = 0)
    (basis : ∀ W ∈ 𝓝 (0 : H), ∃ B : AddSubgroup H, IsOpen (B : Set H) ∧ (B : Set H) ⊆ W)
    (compact : ∀ x : G, ∃ B : AddSubgroup H, IsCompact (B : Set H) ∧ i x ∈ B)
    (F : V × V → V)
    (law : ∀ᶠ z : H × H in 𝓝 0, coord (z.1 + z.2) = F (coord z.1, coord z.2)) :
    ∀ W ∈ 𝓝 (0 : V), ∃ U : AddSubgroup G,
      (∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) ∧
      (∀ x ∈ U, t x ∈ W) ∧ (∀ x ∈ U, ∀ y ∈ U, t (x+y) = F (t x,t y)) := by
  exact small_analytic_subgroups_cover i t coord ht hc hz basis (positive_cover_of_compact i compact) F law

end Q484.Geometry
