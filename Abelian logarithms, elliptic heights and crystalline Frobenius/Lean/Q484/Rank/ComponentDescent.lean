import Q484.Geometry.Density

namespace Q484.Rank
open Q484.Geometry

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- The fixed generator ensures stability of the entire cyclic subgroup.
Restrict the automorphism to the closure before using connectedness. -/
theorem component_zmultiples_stable
    (tr : ∀ a : G, Continuous (fun z : G => a + z))
    (inv : Continuous (fun z : G => -z))
    (x : G) (σ : G ≃+ G) (hc : Continuous σ) (hfix : σ x = x) :
    let B := componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv
    ∀ y ∈ B, σ y ∈ B := by
  let H := pointClosure (AddSubgroup.zmultiples x) tr inv
  have hs : ∀ z ∈ H, σ z ∈ H := by
    intro z hz
    refine mapsTo_closed_extension (S := (AddSubgroup.zmultiples x : Set G))
      (T := closure (AddSubgroup.zmultiples x : Set G)) hc isClosed_closure ?_ hz
    intro w hw
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    rw [map_zsmul, hfix]
    exact subset_closure (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)
  let f : H → H := fun z => ⟨σ z, hs z z.property⟩
  have hf : Continuous f :=
    (hc.comp continuous_subtype_val).subtype_mk (fun z => hs z z.property)
  have hf0 : f 0 = 0 := Subtype.ext (map_zero σ)
  intro B y hy
  obtain ⟨z, hz, rfl⟩ := hy
  refine ⟨f z, ?_, rfl⟩
  change f z ∈ connectedComponent (0 : H)
  simpa only [hf0] using hf.mapsTo_connectedComponent 0 hz

/-- The power carries its given Zariski topology. -/
theorem pointwise_component_stable {ι P : Type*} [AddCommGroup P]
    [TopologicalSpace (ι → P)]
    (tr : ∀ a : ι → P, Continuous (fun z : ι → P => a + z))
    (inv : Continuous (fun z : ι → P => -z))
    (x : ι → P) (σ : P ≃+ P) (hc : Continuous (fun y : ι → P => σ ∘ y))
    (hfix : ∀ i, σ (x i) = x i) :
    let B := componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv
    ∀ y ∈ B, σ ∘ y ∈ B := by
  let e : (ι → P) ≃+ (ι → P) :=
    { toFun := fun y => σ ∘ y
      invFun := fun y => σ.symm ∘ y
      left_inv := fun y => funext fun i => σ.symm_apply_apply (y i)
      right_inv := fun y => funext fun i => σ.apply_symm_apply (y i)
      map_add' := fun y z => funext fun i => map_add σ (y i) (z i) }
  exact component_zmultiples_stable tr inv x e hc (funext hfix)

end Q484.Rank
