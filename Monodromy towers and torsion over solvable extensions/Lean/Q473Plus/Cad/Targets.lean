import Q473Plus.Cad.FiniteTargets

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- A finite set of actual targets, rather than a bound on the levels.
The predicate on a quotient subgroup records which targets are dominated. -/
theorem finite_targets {Y : Type*} (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (target : ∀ j, Subgroup (K j) → Y → Prop)
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (tower : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ j y, target j (H.map (π j)) y) :
    ∃ (b : ℕ) (s : Set Y), s.Finite ∧ ∀ L : Subgroup G,
      IsClosed (L : Set G) → b < L.index →
      ∃ y ∈ s, ∃ j ≤ b, target j (L.map (π j)) y := by
  classical
  obtain ⟨b, hb⟩ := bounded_target_levels π hf (fun j A => ∃ y, target j A y)
    isolated tower
  letI : ∀ k, Finite (Subgroup (K k)) := fun k =>
    Finite.of_injective (fun A : Subgroup (K k) => (A : Set (K k))) SetLike.coe_injective
  let I := Σ j : Fin (b + 1), Subgroup (K j.val)
  let P : I → Prop := fun a => ∃ y, target a.1.val a.2 y
  let f : {a : I // P a} → Y := fun a => Classical.choose a.property
  refine ⟨b, Set.range f, Set.finite_range f, ?_⟩
  intro L hc hi
  obtain ⟨j, hj, hy⟩ := hb L hc hi
  let a : {a : I // P a} := ⟨⟨⟨j, Nat.lt_succ_of_le hj⟩, L.map (π j)⟩, hy⟩
  exact ⟨f a, Set.mem_range_self a, j, hj, Classical.choose_spec hy⟩

end Q473Plus.Cad
