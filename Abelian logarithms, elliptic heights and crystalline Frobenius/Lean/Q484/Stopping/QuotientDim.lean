import Q484.Stopping.Graph

namespace Q484.Stopping

open Module

variable {K V A B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem intersection_inside_finrank (W U : Submodule K V) :
    finrank K (U.comap W.subtype) = finrank K ↥(W ⊓ U) := by
  let e : (U.comap W.subtype) ≃ₗ[K] ↥(W ⊓ U) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

/-- L1246. Each comap realizes the intersection inside its own summand. -/
theorem moved_quotient_dimensions [FiniteDimensional K V] (W U : Submodule K V)
    (he : finrank K W = finrank K U) (hne : W ≠ U) :
    0 < finrank K (W ⧸ U.comap W.subtype) ∧
    finrank K (W ⧸ U.comap W.subtype) = finrank K (U ⧸ W.comap U.subtype) := by
  have hlt : W ⊓ U < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hle : W ≤ U := h ▸ (inf_le_right : W ⊓ U ≤ U)
    exact (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)).ne he
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  have hw := (U.comap W.subtype).finrank_quotient_add_finrank
  have hu := (W.comap U.subtype).finrank_quotient_add_finrank
  rw [intersection_inside_finrank] at hw
  rw [intersection_inside_finrank, inf_comm U W] at hu
  omega

/-- In the coordinates of quotient_coordinates, (u,v) embeds W in A × B,
and a moved W has nonzero second projection. -/
theorem moved_graph_dimensions [FiniteDimensional K V] [FiniteDimensional K A]
    (u : V →ₗ[K] A) (v : V →ₗ[K] B)
    (hi : Function.Injective (u.prod v)) (he : finrank K V = finrank K A)
    (hv : v ≠ 0) :
    0 < finrank K (V ⧸ LinearMap.ker v) ∧
    finrank K (V ⧸ LinearMap.ker v) = finrank K (A ⧸ (LinearMap.ker v).map u) := by
  let f : LinearMap.ker v →ₗ[K] (LinearMap.ker v).map u :=
    (u.comp (LinearMap.ker v).subtype).codRestrict _ (fun x => ⟨x.val, x.property, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply hi
      exact Prod.ext (congrArg Subtype.val h) ((LinearMap.mem_ker.mp x.property).trans
        (LinearMap.mem_ker.mp y.property).symm)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hd := (LinearEquiv.ofBijective f hf).finrank_eq
  have hlt : LinearMap.ker v < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro h
    apply hv
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker v by rw [h]; exact Submodule.mem_top)
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top] at h
  have hw := (LinearMap.ker v).finrank_quotient_add_finrank
  have hu := ((LinearMap.ker v).map u).finrank_quotient_add_finrank
  omega

end Q484.Stopping
