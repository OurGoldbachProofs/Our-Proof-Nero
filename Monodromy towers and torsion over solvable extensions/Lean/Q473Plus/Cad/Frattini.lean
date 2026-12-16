import Q473Plus.Cad.FiniteTargets
import Q473.Limit.Group

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- Frattini generation is required only on a small subgroup inside H.
Its Frattini subgroup may be replaced by any smaller open subgroup. -/
theorem congruence_isolation (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hc : ∀ j, IsClosed ((π j).ker : Set G))
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (H : Subgroup G) (U D : Subgroup G) (hu : IsClosed (U : Set G))
    (huh : U ≤ H) (hd : IsOpen (D : Set G)) (hdu : D ≤ U)
    (hgen : ∀ J : Subgroup G, IsClosed (J : Set G) → J ≤ U →
      (∀ x ∈ U, ∃ y ∈ J, y⁻¹ * x ∈ D) → J = U) :
    ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H := by
  obtain ⟨j, _, hsub⟩ := Q473.Limit.exists_pos_ker_subset π hm hc hs D hd D.one_mem
  have hj : (π j).ker ≤ D := hsub
  refine ⟨j, isolate_overgroup (π j) U H hu (hj.trans hdu) huh ?_⟩
  intro J hJ hJU hmap
  apply hgen J hJ hJU
  intro x hx
  have hmem : π j x ∈ J.map (π j) := by
    rw [hmap]
    exact Subgroup.mem_map_of_mem _ hx
  obtain ⟨y, hy, he⟩ := hmem
  refine ⟨y, hy, hj ?_⟩
  change π j (y⁻¹ * x) = 1
  rw [map_mul, map_inv, he, inv_mul_cancel]

end Q473Plus.Cad
