import Q484.Geometry.Points
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

universe u

namespace Q484.Spread.Tower
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

abbrev Stage := {E : IntermediateField F K // FiniteDimensional F E}

instance : Nonempty (Stage F K) := ⟨⟨⊥, inferInstance⟩⟩

instance : IsDirectedOrder (Stage F K) where
  directed i j := by
    let _ : FiniteDimensional F i.val := i.property
    let _ : FiniteDimensional F j.val := j.property
    exact ⟨⟨i.val ⊔ j.val, inferInstance⟩, show i.val ≤ i.val ⊔ j.val from le_sup_left,
      show j.val ≤ i.val ⊔ j.val from le_sup_right⟩

def rings : Stage F K ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of i.val
  map {i j} f := CommRingCat.ofHom
    (IntermediateField.inclusion (show i.val ≤ j.val from leOfHom f)).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def unionCocone : Cocone (rings F K) where
  pt := CommRingCat.of K
  ι :=
    { app := fun i => CommRingCat.ofHom i.val.val.toRingHom
      naturality := by intros; ext; rfl }

def unionIsColimit [Algebra.IsAlgebraic F K] : IsColimit (unionCocone F K) := by
  apply isColimitOfReflects (forget CommRingCat)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change K at x
    refine ⟨⟨IntermediateField.adjoin F ({x} : Set K), ?_⟩, ⟨x, ?_⟩, rfl⟩
    · exact IntermediateField.finiteDimensional_adjoin
        (fun y _ => Algebra.IsIntegral.isIntegral y)
    · exact IntermediateField.subset_adjoin F _ (Set.mem_singleton x)
  · intro i x y h
    exact ⟨i, 𝟙 i, congrArg (fun z : i.val => z) (Subtype.ext h)⟩

def diagram := (rings F K).op ⋙ Scheme.Spec

def cone : Cone (diagram F K) :=
  Scheme.Spec.mapCone (coneOfCoconeUnop (F := (rings F K).op) (unionCocone F K))

def limit [Algebra.IsAlgebraic F K] : IsLimit (cone F K) :=
  isLimitOfPreserves Scheme.Spec
    (isLimitConeOfCoconeUnop (rings F K).op (unionIsColimit F K))

def structureMap : diagram F K ⟶ (Functor.const _).obj (Spec (.of F)) where
  app i := fieldSpecMap F i.unop.val
  naturality := by
    intro i j f
    change Spec.map ((rings F K).map f.unop) ≫ fieldSpecMap F j.unop.val =
      fieldSpecMap F i.unop.val ≫ 𝟙 (Spec (.of F))
    unfold fieldSpecMap
    rw [Category.comp_id, ← Spec.map_comp]
    rfl

theorem compatibility (i : (Stage F K)ᵒᵖ) :
    (cone F K).π.app i ≫ (structureMap F K).app i = fieldSpecMap F K := by
  change Spec.map ((unionCocone F K).ι.app i.unop) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

end
end Q484.Spread.Tower
