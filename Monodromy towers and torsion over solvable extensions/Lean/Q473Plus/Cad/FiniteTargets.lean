import Q473.Limit.Compact
import Q473.Limit.Diagonal

open Filter Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- A single finite quotient isolating a smaller subgroup by the
Frattini criterion also isolates every closed overgroup. -/
theorem isolate_overgroup {F : Type*} [Group F] (π : G →* F)
    (U H : Subgroup G) (hu : IsClosed (U : Set G)) (hker : π.ker ≤ U)
    (huh : U ≤ H)
    (hgen : ∀ J : Subgroup G, IsClosed (J : Set G) → J ≤ U →
      J.map π = U.map π → J = U)
    (L : Subgroup G) (hl : IsClosed (L : Set G)) (he : L.map π = H.map π) :
    L = H := by
  have mem : ∀ {x y : G}, π x = π y → x⁻¹ * y ∈ U := by
    intro x y h
    apply hker
    change π (x⁻¹ * y) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have huL : U ≤ L := by
    have hh : L ⊓ U = U := by
      apply hgen _ (hl.inter hu) inf_le_right
      refine le_antisymm (Subgroup.map_mono inf_le_right) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hm : π x ∈ L.map π := he.symm ▸ Subgroup.mem_map_of_mem π (huh hx)
      obtain ⟨y, hy, hxy⟩ := hm
      exact ⟨y, ⟨hy, by simpa using U.mul_mem hx (mem hxy.symm)⟩, hxy⟩
    exact hh ▸ (inf_le_left : L ⊓ U ≤ L)
  apply le_antisymm
  · intro x hx
    have hm : π x ∈ H.map π := he ▸ Subgroup.mem_map_of_mem π hx
    obtain ⟨y, hy, hxy⟩ := hm
    simpa using H.mul_mem hy (huh (mem hxy))
  · intro x hx
    have hm : π x ∈ L.map π := he.symm ▸ Subgroup.mem_map_of_mem π hx
    obtain ⟨y, hy, hxy⟩ := hm
    simpa using L.mul_mem hy (huL (mem hxy))

/-- Compactness of the space of closed subgroups, in finite-coordinate form. -/
theorem closed_image_subsequence (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y}) (L : ℕ → Subgroup G) :
    ∃ (φ : ℕ → ℕ) (H : Subgroup G), StrictMono φ ∧ IsClosed (H : Set G) ∧
       ∀ k, ∀ᶠ i in atTop, (L (φ i)).map (π k) = H.map (π k) := by
  letI : ∀ k, Finite (Subgroup (K k)) := fun k =>
    Finite.of_injective (fun A : Subgroup (K k) => (A : Set (K k))) SetLike.coe_injective
  obtain ⟨φ, J, hφ, hJ⟩ := Q473.Limit.exists_stabilizing_subseq
    (X := fun k => Subgroup (K k)) (fun i k => (L i).map (π k))
  obtain ⟨H, hc, he, _⟩ := Q473.Limit.exists_closed_subgroup_limit
    π (fun i => L (φ i)) J hf hJ
  exact ⟨φ, H, hφ, hc, fun k => by rw [he k]; exact hJ k⟩

/-- Once every infinite-index tower reaches a good level, a uniformly
bounded set of levels detects all sufficiently large finite indices. -/
theorem bounded_target_levels (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (good : ∀ j, Subgroup (K j) → Prop)
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (tower : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ j, good j (H.map (π j))) :
    ∃ b : ℕ, ∀ L : Subgroup G, IsClosed (L : Set G) → b < L.index →
      ∃ j ≤ b, good j (L.map (π j)) := by
  by_contra! h
  choose L hc hi hbad using h
  obtain ⟨φ, H, hφ, hh, he⟩ := closed_image_subsequence π hf L
  have hinf : H.index = 0 := by
    by_contra hn
    obtain ⟨j, hj⟩ := isolated H hh hn
    obtain ⟨i, hmax, him⟩ := ((eventually_ge_atTop H.index).and (he j)).exists
    have e := hj _ (hc _) him
    have ha := hi (φ i)
    rw [e] at ha
    exact (not_lt_of_ge (hmax.trans (hφ.id_le i))) ha
  obtain ⟨j, hj⟩ := tower H hh hinf
  obtain ⟨i, hmax, him⟩ := ((eventually_ge_atTop j).and (he j)).exists
  apply hbad (φ i) j (hmax.trans (hφ.id_le i))
  rwa [him]

end Q473Plus.Cad
