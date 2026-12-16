import Q484.Geometry.Closure

namespace Q484.Geometry

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

/-- The image of the cyclic closure lies in the closure of the new orbit.
This inclusion also applies when the original closure is proper (§11). -/
theorem nsmul_mem_cyclic_closure (x : A) (n : ℕ)
    (hc : Continuous (fun y : A => n • y))
    {y : A} (hy : y ∈ closure (AddSubgroup.zmultiples x : Set A)) :
    n • y ∈ closure (AddSubgroup.zmultiples (n • x) : Set A) := by
  refine mapsTo_closed_extension (S := (AddSubgroup.zmultiples x : Set A))
    hc isClosed_closure ?_ hy
  intro z hz
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact subset_closure (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, smul_comm m n x⟩)

/-- §2, line 208. Only multiplication by the chosen integer is required
to be continuous and surjective on geometric points. -/
theorem dense_zmultiples_nsmul (x : A) (n : ℕ)
    (hx : Dense (AddSubgroup.zmultiples x : Set A))
    (hc : Continuous (fun y : A => n • y))
    (hs : Function.Surjective (fun y : A => n • y)) :
    Dense (AddSubgroup.zmultiples (n • x) : Set A) := by
  intro z
  obtain ⟨y, rfl⟩ := hs z
  exact nsmul_mem_cyclic_closure x n hc (hx y)

/-- §11, lines 3986–3989. A multiple lying in the identity component
generates a dense subgroup there when multiplication is onto that component. -/
theorem dense_zmultiples_in_component (x : A) (n : ℕ) (B : AddSubgroup A)
    (hB : (B : Set A) ⊆ closure (AddSubgroup.zmultiples x : Set A))
    (hx : n • x ∈ B) (hc : Continuous (fun y : A => n • y))
    (hs : Function.Surjective (fun y : B => n • y)) :
    Dense (AddSubgroup.zmultiples (⟨n • x, hx⟩ : B) : Set B) := by
  intro z
  obtain ⟨y, rfl⟩ := hs z
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ (nsmul_mem_cyclic_closure x n hc (hB y.property))
  intro w hw
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  refine ⟨m • (⟨n • x, hx⟩ : B), AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩, ?_⟩
  exact map_zsmul B.subtype m (⟨n • x, hx⟩ : B)

end Q484.Geometry
