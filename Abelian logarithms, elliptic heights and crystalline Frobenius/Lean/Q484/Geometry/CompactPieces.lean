import Q484.Geometry.Multiples

namespace Q484.Geometry

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Only the preimage of the open subgroup must be open. No closedness,
injectivity or global surjectivity is required of the compact parametrization. -/
theorem compact_image_positive_multiple {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    (f : A →+ G) (hf : Continuous f)
    (U : AddSubgroup G) (hu : IsOpen (U : Set G)) (x : G) (hx : x ∈ f.range) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨n, hn, ha⟩ := compact_positive_multiple (U.comap f) (hu.preimage hf) a
  exact ⟨n, hn, by rw [← map_nsmul]; exact ha⟩

/-- Pointwise compact subgroup coverage suffices, including in non-Hausdorff groups. -/
theorem compact_pieces_positive_multiple [IsTopologicalAddGroup G]
    (cover : ∀ x : G, ∃ H : AddSubgroup G, IsCompact (H : Set G) ∧ x ∈ H)
    (U : AddSubgroup G) (hu : IsOpen (U : Set G)) (x : G) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  obtain ⟨H, hc, hx⟩ := cover x
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hc
  exact compact_image_positive_multiple H.subtype continuous_subtype_val U hu x
    ⟨⟨x, hx⟩, rfl⟩

end Q484.Geometry
