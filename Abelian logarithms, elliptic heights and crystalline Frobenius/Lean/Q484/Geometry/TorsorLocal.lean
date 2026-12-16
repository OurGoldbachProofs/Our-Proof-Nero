import Q484.Geometry.PointContinuity

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Q484.Geometry
noncomputable section
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

abbrev openSource (A : Over (Spec (.of K))) (U : A.left.Opens) :=
  Over.mk (U.ι ≫ A.hom)

def openArrow (A : Over (Spec (.of K))) (U : A.left.Opens) : openSource A U ⟶ A :=
  Over.homMk U.ι rfl

variable {A : Over (Spec (.of K))} (U : A.left.Opens)

private theorem pointRange (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) : Set.range x.left ⊆ Set.range U.ι := by
  rw [U.range_ι]
  rintro _ ⟨y, rfl⟩
  rw [show y = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
  exact hx

def liftOpenPoint (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) :
    Over.mk (fieldSpecMap K L) ⟶ openSource A U :=
  Over.homMk (IsOpenImmersion.lift U.ι x.left (pointRange U x hx)) (by
    change IsOpenImmersion.lift U.ι x.left (pointRange U x hx) ≫ U.ι ≫ A.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w x)

theorem liftOpenPoint_fac (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) :
    liftOpenPoint U x hx ≫ openArrow A U = x := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac U.ι x.left (pointRange U x hx)

private theorem sectionImage_iff {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (W : Y.Opens) (s : Γ(Y, W)) (V : Set L) (y : Spec (.of L) ⟶ Y) :
    (∃ h : y (⊥ : PrimeSpectrum L) ∈ W, sectionValue W s y h ∈ V) ↔
    ∃ h : (y ≫ j) (⊥ : PrimeSpectrum L) ∈ j ''ᵁ W,
      sectionValue (j ''ᵁ W) ((j.appIso W).inv s) (y ≫ j) h ∈ V := by
  have he (h : y (⊥ : PrimeSpectrum L) ∈ W) :
      sectionValue W s y h = sectionValue (j ''ᵁ W) ((j.appIso W).inv s)
        (y ≫ j) ((j.preimage_image_eq W).ge h) := by
    have ht : ⊤ ≤ y ⁻¹ᵁ W := by
      intro z _
      change y z ∈ W
      rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
      exact h
    have hh := Scheme.Hom.appLE_comp_appLE y j (j ''ᵁ W) W ⊤ (j.preimage_image_eq W).ge ht
    rw [← j.appIso_hom' W] at hh
    have hsec := congrArg (fun g : Γ(X, j ''ᵁ W) ⟶ Γ(Spec (.of L), ⊤) =>
      (Scheme.ΓSpecIso (.of L)).hom (g ((j.appIso W).inv s))) hh
    have hi := ConcreteCategory.congr_hom (j.appIso W).inv_hom_id s
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hsec hi
    rw [hi] at hsec
    exact hsec
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨(j.preimage_image_eq W).ge h, (he h) ▸ hs⟩
  · rintro ⟨h, hs⟩
    have hy := (j.preimage_image_eq W).le (show y (⊥ : PrimeSpectrum L) ∈ j ⁻¹ᵁ (j ''ᵁ W) from h)
    exact ⟨hy, (he hy).symm ▸ hs⟩

attribute [local instance] fieldPointTopology

theorem liftOpenPoint_continuous [TopologicalSpace L] :
    Continuous (fun x : {x : Over.mk (fieldSpecMap K L) ⟶ A //
        x.left (⊥ : PrimeSpectrum L) ∈ U} => liftOpenPoint U x.val x.property) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨W, s, V, hV, rfl⟩
  have ho := (fieldPoint_isOpen (A := A) (L := L) (U.ι ''ᵁ W)
    ((U.ι.appIso W).inv s) V hV).preimage
      (continuous_subtype_val (p := fun x : Over.mk (fieldSpecMap K L) ⟶ A =>
        x.left (⊥ : PrimeSpectrum L) ∈ U))
  convert ho using 1
  ext x
  have h := sectionImage_iff U.ι W s V (liftOpenPoint U x.val x.property).left
  have hfac : (liftOpenPoint U x.val x.property).left ≫ U.ι = x.val.left :=
    IsOpenImmersion.lift_fac U.ι x.val.left (pointRange U x.val x.property)
  rw [hfac] at h
  exact h

end
end Q484.Geometry
