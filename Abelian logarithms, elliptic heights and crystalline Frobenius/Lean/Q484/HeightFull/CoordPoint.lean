import Q484.HeightFull.EtaleFibres

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {O T : Type} [CommRing O] [CommRing T]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of O)) [IsAffine X]

noncomputable def coordMap : O →+* Γ(X, ⊤) :=
  (Spec.preimage (X.isoSpec.inv ≫ f)).hom

theorem coordMap_spec :
    Spec.map (CommRingCat.ofHom (coordMap f)) = X.isoSpec.inv ≫ f :=
  Spec.map_preimage _

theorem coordMap_finite [IsFinite f] : (coordMap f).Finite := by
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (coordMap f))).mp
  rw [coordMap_spec]
  infer_instance

theorem coordMap_etale [Etale f] : (coordMap f).Etale := by
  have h : Etale (Spec.map (CommRingCat.ofHom (coordMap f))) := by
    rw [coordMap_spec]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
  exact h

noncomputable def coordPoint (r : O →+* T) :
    letI : Algebra O Γ(X, ⊤) := (coordMap f).toAlgebra
    letI : Algebra O T := r.toAlgebra
    (Γ(X, ⊤) →ₐ[O] T) ≃ {x : Spec (.of T) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom r)} := by
  letI : Algebra O Γ(X, ⊤) := (coordMap f).toAlgebra
  letI : Algebra O T := r.toAlgebra
  let g (a : Γ(X, ⊤) →ₐ[O] T) := Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.isoSpec.inv
  have hg (a : Γ(X, ⊤) →ₐ[O] T) : g a ≫ f = Spec.map (CommRingCat.ofHom r) := by
    unfold g
    rw [Category.assoc, ← coordMap_spec, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))
  refine Equiv.ofBijective (fun a => ⟨g a,hg a⟩) ⟨?_,?_⟩
  · intro a b h
    have e : g a = g b := congrArg Subtype.val h
    unfold g at e
    have he := Spec.map_injective ((cancel_mono X.isoSpec.inv).mp e)
    exact AlgHom.ext fun z => ConcreteCategory.congr_hom he z
  · rintro ⟨x,hx⟩
    let b := Spec.preimage (x ≫ X.isoSpec.hom)
    have hb : Spec.map b = x ≫ X.isoSpec.hom := Spec.map_preimage _
    have hw : CommRingCat.ofHom (coordMap f) ≫ b = CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, coordMap_spec, hb, Category.assoc, Iso.hom_inv_id_assoc, hx]
    let a : Γ(X, ⊤) →ₐ[O] T := { b.hom with commutes' := fun z => ConcreteCategory.congr_hom hw z }
    refine ⟨a,Subtype.ext ?_⟩
    change Spec.map b ≫ X.isoSpec.inv = x
    rw [hb,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Q484.Height
