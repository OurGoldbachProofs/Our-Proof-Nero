import Q473Plus.Effect.Frame

namespace Q473Plus.Effect.Coleman
open Q473.Polar

variable {X : Type*} [AddCommGroup X] [Module ℚ X] {i P : ℕ}

theorem coordinate_frame (D : IntersectionCoordinates i) (s : PolarPrime P)
    (Z : X →+ X) (E : AddSubgroup X) (S : Submodule ℚ X)
    (hZ : ∀ x ∈ E, Z x ∈ E)
    (α : (Fin D.n → ℤ) →+ X) (β : (Fin (2*i) → ℤ) →+ X)
    (ha : Function.Injective α) (hb : Function.Injective β)
    (ea : ∀ x, x ∈ E ↔ ∃ a, α a = x)
    (eb : ∀ x, x ∈ E ⊓ S.toAddSubgroup ↔ ∃ a, β a = x)
    (hj : ∀ a, α (D.j a) = β a) (hz : ∀ a, α (D.Z a) = Z (β a)) :
    ∃ e : intersectionLattice s.p D.j D.Z ≃+
        slice (polarT s.prime.ne_zero s.a s.c Z) (E.prod E) (S.prod S),
      ∀ x, s.p • (e x).val = polarMix s.a s.c (β x.val.1, β x.val.2) := by
  let A := intersectionLattice s.p D.j D.Z
  let B := slice (polarT s.prime.ne_zero s.a s.c Z) (E.prod E) (S.prod S)
  let f := (β.prodMap β).comp A.subtype
  let g := (unmixed s).comp B.subtype
  have hf : Function.Injective f := by
    intro x y h
    change (β x.val.1, β x.val.2) = (β y.val.1, β y.val.2) at h
    exact Subtype.ext (Prod.ext (hb (congrArg Prod.fst h)) (hb (congrArg Prod.snd h)))
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (unmixed_injective s h)
  have eq (z : X × X) : (∃ x, f x = z) ↔ ∃ y, g y = z := by
    have aux : (∃ y, g y = z) ↔ ∃ y ∈ B, unmixed s y = z := by
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨y.val,y.property,hy⟩
      · rintro ⟨y,hy,h⟩
        exact ⟨⟨y,hy⟩,h⟩
    rw [aux, slice_image s Z E S hZ, AddSubgroup.mem_prod, eb, eb]
    constructor
    · rintro ⟨⟨⟨x,y⟩,h⟩,rfl⟩
      obtain ⟨w,hw⟩ := (mem_intersectionLattice _ _ _ x y).mp h
      refine ⟨⟨⟨x,rfl⟩,⟨y,rfl⟩⟩, α w, (ea _).mpr ⟨w,rfl⟩, ?_⟩
      change β y - Z (β x) = _
      rw [← map_nsmul, hw, map_sub, hj, hz]
    · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩, w, hw, he⟩
      obtain ⟨u,rfl⟩ := (ea _).mp hw
      refine ⟨⟨(x,y), (mem_intersectionLattice _ _ _ x y).mpr ⟨u,ha ?_⟩⟩, Prod.ext hx hy⟩
      rw [map_nsmul, map_sub, hj, hz, hx, hy, he]
  obtain ⟨e,he⟩ := equiv_common_image f g hf hg eq
  refine ⟨e, fun x => ?_⟩
  have h : unmixed s (e x).val = (β x.val.1, β x.val.2) := he x
  rw [unmixed_apply] at h
  rw [← h, polarMix_unmix]

end Q473Plus.Effect.Coleman
