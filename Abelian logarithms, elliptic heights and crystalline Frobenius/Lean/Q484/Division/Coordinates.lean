import Q484.Readout.SchemeGrid

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

namespace Q484.Division
universe u
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  {E : Over (Spec (.of K))}

/-- Values at the point of regular functions on all affine open neighbourhoods. -/
def pointCoordinates (b : fieldRows E Ω) : Set Ω :=
  {z | ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ E.left), IsOpenImmersion j ∧
    ∃ w : Spec (.of Ω) ⟶ Spec R, w ≫ j = b.toMul.left ∧
      ∃ r : R, (Spec.preimage w).hom r = z}

private theorem chartValue_mem (D : IntermediateField K Ω) {X : Scheme.{u}}
    (y : Spec (.of D) ⟶ X) {R : CommRingCat.{u}} (j : Spec R ⟶ X)
    (hj : IsOpenImmersion j) (w : Spec (.of Ω) ⟶ Spec R)
    (hw : w ≫ j = fieldSpecMap D Ω ≫ y) (r : R) :
    (Spec.preimage w).hom r ∈ D := by
  have h : Set.range y ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    let a := (⊥ : PrimeSpectrum Ω)
    refine ⟨w a, ?_⟩
    rw [show z = fieldSpecMap D Ω a from Subsingleton.elim _ _]
    exact congrArg (fun f : Spec (.of Ω) ⟶ X => f a) hw
  let v := IsOpenImmersion.lift j y h
  have hv : v ≫ j = y := IsOpenImmersion.lift_fac j y h
  have he : Spec.preimage v ≫ CommRingCat.ofHom (algebraMap D Ω) = Spec.preimage w := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    apply (cancel_mono j).mp
    rw [Category.assoc, hv, hw]
  rw [← he]
  exact ((Spec.preimage v).hom r).property

private theorem liftChart (D : IntermediateField K Ω) (b : fieldRows E Ω)
    (hb : pointCoordinates b ⊆ (D : Set Ω)) {R : CommRingCat.{u}}
    (j : Spec R ⟶ E.left) (hj : IsOpenImmersion j)
    (h : Set.range b.toMul.left ⊆ Set.range j) :
    ∃ y : Spec (.of D) ⟶ E.left, fieldSpecMap D Ω ≫ y = b.toMul.left := by
  let w := IsOpenImmersion.lift j b.toMul.left h
  have hw : w ≫ j = b.toMul.left := IsOpenImmersion.lift_fac j b.toMul.left h
  have hr (r : R) : (Spec.preimage w).hom r ∈ D := hb ⟨R, j, hj, w, hw, r, rfl⟩
  let c := (Spec.preimage w).hom.codRestrict D.toSubring hr
  have hc : fieldSpecMap D Ω ≫ Spec.map (CommRingCat.ofHom c) = w := by
    unfold fieldSpecMap
    rw [← Spec.map_comp, ← Spec.map_preimage w]
    apply congrArg Spec.map
    ext z
    rfl
  exact ⟨Spec.map (CommRingCat.ofHom c) ≫ j, by rw [← Category.assoc, hc, hw]⟩

/-- The field-of-definition test in §2, with arbitrary intermediate field. -/
theorem descends_iff_coordinates [GrpObj E] (D : IntermediateField K Ω) (b : fieldRows E Ω) :
    (∃ x, towerPoints K D Ω E x = b) ↔ pointCoordinates b ⊆ (D : Set Ω) := by
  constructor
  · rintro ⟨x, rfl⟩ _ ⟨R, j, hj, w, hw, r, rfl⟩
    exact chartValue_mem D x.toMul.left j hj w hw r
  intro hb
  let i := E.left.affineCover.idx (b.toMul.left (⊥ : PrimeSpectrum Ω))
  let j := E.left.affineCover.f i
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have h : Set.range b.toMul.left ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [show z = (⊥ : PrimeSpectrum Ω) from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
    exact E.left.affineCover.covers _
  obtain ⟨y, hy⟩ := liftChart D b hb j hj h
  have hw : y ≫ E.hom = fieldSpecMap K D := by
    have : Epi (fieldSpecMap D Ω) := fieldSpecMap_epi _ _
    apply (cancel_epi (fieldSpecMap D Ω)).mp
    rw [← Category.assoc, hy]
    exact (Over.w b.toMul).trans (Over.w (towerArrow K D Ω)).symm
  refine ⟨Additive.ofMul (Over.homMk y hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hy

end Q484.Division
