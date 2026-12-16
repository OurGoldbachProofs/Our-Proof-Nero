import Q473Plus.Surface.ExpSquare

namespace Q473Plus.Surface

variable {G H : Type*} [Group G] [Group H]

theorem squares_preimage (ι : G →* H) (inj : Function.Injective ι)
    (U Z : Subgroup H) (central : Z ≤ Subgroup.center H)
    (inside : U ⊔ Z ≤ ι.range)
    (su : ∀ g ∈ U, ∃ u ∈ U, u^2 = g) (sz : ∀ g ∈ Z, ∃ z ∈ Z, z^2 = g)
    (x : (U ⊔ Z).comap ι) : ∃ y : (U ⊔ Z).comap ι, y^2 = x := by
  obtain ⟨u,hu,eq⟩ := square_central_join U Z central su sz (ι x.val) x.property
  obtain ⟨y,rfl⟩ := inside hu
  refine ⟨⟨y,hu⟩,?_⟩
  apply Subtype.ext
  apply inj
  change ι (y^2) = ι x.val
  rw [map_pow,eq]

theorem local_image_bounds [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (ι : G →* H) (ct : Continuous ι) (U Z : Subgroup H)
    (central : Z ≤ Subgroup.center H) (inside : U ⊔ Z ≤ ι.range)
    (op : IsClosed (((U ⊔ Z).comap ι : Subgroup G) : Set G))
    (R : Subgroup H) (eq : R = ((U ⊔ Z).comap ι).map ι) :
    U ≤ R.topologicalClosure ∧ R.topologicalClosure ≤ U ⊔ Subgroup.center H := by
  have cl : IsClosed (R : Set H) := by
    rw [eq]
    exact (op.isCompact.image ct).isClosed
  have e : R = U ⊔ Z := by
    rw [eq]
    apply le_antisymm
    · rintro _ ⟨g,hg,rfl⟩
      exact hg
    · intro h hh
      obtain ⟨g,rfl⟩ := inside hh
      exact ⟨g,hh,rfl⟩
  have c : R.topologicalClosure ≤ R := Subgroup.topologicalClosure_minimal _ le_rfl cl
  exact ⟨(show U ≤ R by rw [e]; exact le_sup_left).trans (Subgroup.le_topologicalClosure _),
    c.trans (by rw [e]; exact sup_le_sup le_rfl central)⟩

end Q473Plus.Surface
