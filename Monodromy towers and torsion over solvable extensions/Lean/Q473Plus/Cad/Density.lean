import Q473Plus.Cad.Sections

open Filter Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- Escape from an increasing exhaustion by proper closed exceptional sets
would produce a single cover of arbitrarily large geometric degree whose
lifting locus escapes every exceptional set. -/
theorem dense_lifting_cover {X : Type*} (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hker : Antitone (fun j => (π j).ker))
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x g, ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (Z : ℕ → Set X) (hz : Monotone Z)
    (escape : ∀ n, ∃ x ∉ Z n, (L x).index = 0 ∨ n < (L x).index)
    (C : ℕ) :
    ∃ T : Subgroup G, IsClosed (T : Set G) ∧ T.FiniteIndex ∧
      C < (T.comap D.subtype).index ∧
      (∀ g : G, ∃ y ∈ T, y⁻¹ * g ∈ D) ∧
      ∀ n, ∃ x ∉ Z n, L x ≤ T := by
  choose x hx hi using escape
  obtain ⟨φ, T, hφ, _, hclosed, hfin, hlift, hsurj, hgrow⟩ :=
    section_tower π hf hker isolated D hd (fun i => L (x i)) (fun i => hc (x i))
      hi (fun i => hs (x i))
  obtain ⟨j, hj⟩ := (hgrow.eventually (eventually_gt_atTop C)).exists
  refine ⟨T j, hclosed j, hfin j, hj, hsurj j, fun n => ?_⟩
  obtain ⟨i, hi', hl⟩ := ((eventually_ge_atTop n).and (hlift j)).exists
  exact ⟨x (φ i), fun h => hx _ (hz (hi'.trans (hφ.id_le i)) h), hl⟩

end Q473Plus.Cad
