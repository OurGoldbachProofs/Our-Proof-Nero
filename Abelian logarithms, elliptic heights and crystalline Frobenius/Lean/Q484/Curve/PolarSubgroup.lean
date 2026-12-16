import Q484.Curve.ProjectionDescent
import Q484.Rank.AbelianSubgroup

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem polarSubgroup (A : AbelianVariety ℚ) :
    letI := baseTopology A Ω
    ∀ H : AddSubgroup (A.pointsOver Ω),
      IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
      ∃ (C : AbelianVariety Ω) (r : C.points ≃+ H)
        (i : C.variety ⟶ (powerBaseObject A).variety) (_ : IsMonHom i),
        IsClosedImmersion i.left ∧ ∀ x : C.points,
          (extendedPoints A).symm (Additive.ofMul (x.toMul ≫ i)) = H.subtype (r x) := by
  letI := baseTopology A Ω
  intro H hc hk
  let e : A.pointsOver Ω ≃+ (powerBaseObject A).points := extendedPoints A
  have hi : Topology.IsInducing e := by
    let t : (powerBaseObject A).points → (powerBaseObject A).variety.left :=
      fun y => pointSupport (powerBaseObject A).variety y.toMul
    constructor
    change _ = TopologicalSpace.induced e (TopologicalSpace.induced t _)
    rw [induced_compose] <;> rfl
  let u : A.pointsOver Ω ≃ₜ (powerBaseObject A).points :=
    { toEquiv := e.toEquiv
      continuous_toFun := hi.continuous
      continuous_invFun := hi.continuous_iff.mpr (by
        change Continuous (fun x => e (e.symm x))
        simp only [AddEquiv.apply_symm_apply]
        exact continuous_id) }
  let S := H.map e.toAddMonoidHom
  have hs : IsClosed (S : Set (powerBaseObject A).points) := u.isClosedMap _ hc
  have ht : IsConnected (S : Set (powerBaseObject A).points) := hk.image u u.continuous.continuousOn
  obtain ⟨C,i,him,hcl,hr⟩ := abelian_subgroup (powerBaseObject A) S hs ht
  let f := C.trivialExtension.pointMap (powerBaseObject A).trivialExtension i
  have hinj : Function.Injective f := by
    intro x y h
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun z : (powerBaseObject A).points => z.toMul.left) h
  let g := e.symm.toAddMonoidHom.comp f
  have hg : g.range = H := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have h : f y ∈ S := hr ▸ (show f y ∈ f.range from ⟨y,rfl⟩)
      obtain ⟨z,hz,hzy⟩ := h
      change e.symm (f y) ∈ H
      rw [← hzy]
      exact (e.symm_apply_apply z).symm ▸ hz
    · intro hx
      have h : e x ∈ S := ⟨x,hx,rfl⟩
      rw [← hr] at h
      obtain ⟨y,hy⟩ := h
      exact ⟨y, (congrArg e.symm hy).trans (e.symm_apply_apply x)⟩
  let j := g.codRestrict H (fun x => by rw [← hg]; exact ⟨x,rfl⟩)
  have hj : Function.Bijective j := by
    constructor
    · exact fun _ _ h => hinj (e.symm.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx⟩ := (show y.val ∈ g.range by rw [hg]; exact y.property)
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨C, AddEquiv.ofBijective j hj, i, him, hcl, fun _ => rfl⟩

theorem polarOfImmersion
    (res : ∀ (A : AbelianVariety ℚ) (C : AbelianVariety Ω)
      (i : C.variety ⟶ (powerBaseObject A).variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (D : AbelianVariety Ω) (φ : (powerBaseObject A).variety ⟶ D.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left) :
    ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ (C D : AbelianVariety Ω) (r : C.points ≃+ H)
          (i : C.variety ⟶ (powerBaseObject A).variety) (_ : IsMonHom i)
          (φ : (powerBaseObject A).variety ⟶ D.variety),
          IsMonHom φ ∧ (∀ x : C.points,
            (extendedPoints A).symm (Additive.ofMul (x.toMul ≫ i)) = H.subtype (r x)) ∧
          IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left := by
  intro A H hc hk _ _
  obtain ⟨C,r,i,hi,hcl,hr⟩ := polarSubgroup A H hc hk
  obtain ⟨D,φ,hφ,hf,hs,he⟩ := res A C i hcl
  exact ⟨C,D,r,i,hi,φ,hφ,hr,hf,hs,he⟩

end
end Q484.Curve

