import Q473Plus.Cad.FiniteTargets

open Filter Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- Rational sections remain surjective on the arithmetic quotient after
the limit of finite congruence images. The quotient need not be finite. -/
theorem limit_surjective (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : ℕ → Subgroup G) (hs : ∀ i x, ∃ y ∈ L i, y⁻¹ * x ∈ D)
    (H : Subgroup G) (he : ∀ k, ∀ᶠ i in atTop, (L i).map (π k) = H.map (π k))
    (hl : ∀ y, (∀ k, π k y ∈ H.map (π k)) → y ∈ H) :
    ∀ x : G, ∃ y ∈ H, y⁻¹ * x ∈ D := by
  intro x
  choose v hv hw using fun i => hs i x
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map v atTop)
  have hp : MapClusterPt y atTop v := hy
  have hc : IsClosed {z : G | z⁻¹ * x ∈ D} :=
    hd.preimage (continuous_inv.mul continuous_const)
  refine ⟨y, hl y ?_, hc.mem_of_mapClusterPt hp (Eventually.of_forall hw)⟩
  intro k
  have hclosed : IsClosed {z : G | π k z ∈ H.map (π k)} := by
    have heq : {z : G | π k z ∈ H.map (π k)} =
        ⋃ b ∈ (H.map (π k) : Set (K k)), {z | π k z = b} := by
      ext z
      simp [eq_comm]
    rw [heq]
    exact (Set.toFinite _).isClosed_biUnion fun b _ => hf k b
  apply hclosed.mem_of_mapClusterPt hp
  filter_upwards [he k] with i hi
  change π k (v i) ∈ H.map (π k)
  rw [← hi]
  exact Subgroup.mem_map_of_mem _ (hv i)

/-- A sequence of unbounded-index images, with infinite index encoded by
zero, has a subsequence converging to a closed infinite-index image. -/
theorem escaping_subsequence (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (L : ℕ → Subgroup G) (hc : ∀ i, IsClosed (L i : Set G))
    (hi : ∀ i, (L i).index = 0 ∨ i < (L i).index) :
    ∃ (φ : ℕ → ℕ) (H : Subgroup G), StrictMono φ ∧ IsClosed (H : Set G) ∧
      H.index = 0 ∧ (∀ k, ∀ᶠ i in atTop, (L (φ i)).map (π k) = H.map (π k)) ∧
      ∀ x, (∀ k, π k x ∈ H.map (π k)) → x ∈ H := by
  letI : ∀ k, Finite (Subgroup (K k)) := fun k =>
    Finite.of_injective (fun A : Subgroup (K k) => (A : Set (K k))) SetLike.coe_injective
  obtain ⟨φ, J, hφ, hJ⟩ := Q473.Limit.exists_stabilizing_subseq
    (X := fun k => Subgroup (K k)) (fun i k => (L i).map (π k))
  obtain ⟨H, hh, he, hl⟩ := Q473.Limit.exists_closed_subgroup_limit
    π (fun i => L (φ i)) J hf hJ
  have hm (k : ℕ) : ∀ᶠ i in atTop, (L (φ i)).map (π k) = H.map (π k) := by
    rw [he k]
    exact hJ k
  refine ⟨φ, H, hφ, hh, ?_, hm, fun x hx => (hl x).2 ?_⟩
  · by_contra hn
    obtain ⟨j, hj⟩ := isolated H hh hn
    obtain ⟨i, hmax, him⟩ := ((eventually_ge_atTop H.index).and (hm j)).exists
    have ha := hi (φ i)
    rw [hj _ (hc _) him] at ha
    exact ha.elim hn (not_lt_of_ge (hmax.trans (hφ.id_le i)))
  · intro j
    rw [← he j]
    exact hx j

end Q473Plus.Cad
