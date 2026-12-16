import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

universe u
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

private theorem affineFixed (H : Subgroup (Ω ≃ₐ[K] Ω)) {R : CommRingCat.{u}}
    (x : Spec (.of Ω) ⟶ Spec R)
    (hx : ∀ σ ∈ H, Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x = x) :
    ∃ y : Spec (.of (IntermediateField.fixedField H)) ⟶ Spec R,
      fieldSpecMap (IntermediateField.fixedField H) Ω ≫ y = x := by
  have hr (z : R) : (Spec.preimage x).hom z ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have h : Spec.preimage x ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom =
        Spec.preimage x := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, hx σ hσ]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) z
  let c := (Spec.preimage x).hom.codRestrict (IntermediateField.fixedField H).toSubring hr
  refine ⟨Spec.map (CommRingCat.ofHom c), ?_⟩
  unfold fieldSpecMap
  rw [← Spec.map_comp, ← Spec.map_preimage x]
  apply congrArg Spec.map
  ext z
  rfl

private theorem openFixed (H : Subgroup (Ω ≃ₐ[K] Ω)) {X : Scheme.{u}}
    (x : Spec (.of Ω) ⟶ X)
    (hx : ∀ σ ∈ H, Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x = x)
    {R : CommRingCat.{u}} (j : Spec R ⟶ X) (hj : IsOpenImmersion j)
    (h : Set.range x ⊆ Set.range j) :
    ∃ y : Spec (.of (IntermediateField.fixedField H)) ⟶ X,
      fieldSpecMap (IntermediateField.fixedField H) Ω ≫ y = x := by
  obtain ⟨y, hy⟩ := affineFixed H (IsOpenImmersion.lift j x h) (by
    intro σ hσ
    apply (cancel_mono j).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac, hx σ hσ])
  exact ⟨y ≫ j, by rw [← Category.assoc, hy, IsOpenImmersion.lift_fac]⟩

private theorem schemeFixed (H : Subgroup (Ω ≃ₐ[K] Ω)) {X : Scheme.{u}}
    (x : Spec (.of Ω) ⟶ X)
    (hx : ∀ σ ∈ H, Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x = x) :
    ∃ y : Spec (.of (IntermediateField.fixedField H)) ⟶ X,
      fieldSpecMap (IntermediateField.fixedField H) Ω ≫ y = x := by
  let i := X.affineCover.idx (x (⊥ : PrimeSpectrum Ω))
  let j := X.affineCover.f i
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have h : Set.range x ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [show z = (⊥ : PrimeSpectrum Ω) from Subsingleton.elim _ _]
    exact X.affineCover.covers _
  exact openFixed H x hx j hj h

/-- A geometric point fixed by a subgroup descends to its fixed field. -/
theorem descendFixed (E : Over (Spec (.of K))) [GrpObj E]
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (b : schemePoints E (Over.mk (fieldSpecMap K Ω)))
    (hb : ∀ σ ∈ H, σ • b = b) :
    ∃ x, towerPoints K (IntermediateField.fixedField H) Ω E x = b := by
  obtain ⟨y, hy⟩ := schemeFixed H b.toMul.left (by
    intro σ hσ
    exact congrArg (fun a : schemePoints E (Over.mk (fieldSpecMap K Ω)) => a.toMul.left)
      (hb σ hσ))
  have hw : y ≫ E.hom = fieldSpecMap K (IntermediateField.fixedField H) := by
    have : Epi (fieldSpecMap (IntermediateField.fixedField H) Ω) := fieldSpecMap_epi _ _
    apply (cancel_epi (fieldSpecMap (IntermediateField.fixedField H) Ω)).mp
    rw [← Category.assoc, hy]
    exact (Over.w b.toMul).trans (Over.w (towerArrow K (IntermediateField.fixedField H) Ω)).symm
  refine ⟨Additive.ofMul (Over.homMk y hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hy

end Q484.Division
