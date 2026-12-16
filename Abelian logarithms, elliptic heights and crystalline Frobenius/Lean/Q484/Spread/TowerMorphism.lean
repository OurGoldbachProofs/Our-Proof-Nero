import Q484.Spread.Tower
import Q484.Spread.Morphism

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

universe u

namespace Q484.Spread.Tower
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {X Y : Scheme.{u}} (x : X ⟶ Spec (.of F)) (y : Y ⟶ Spec (.of F))

def projection (E : IntermediateField F K) :
    pullback (fieldSpecMap F K) x ⟶ pullback (fieldSpecMap F E) x :=
  baseProjection (fieldSpecMap E K) x (by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl)

theorem fieldMap_flat_surjective : Flat (fieldSpecMap F K) ∧ Surjective (fieldSpecMap F K) := by
  apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).mpr
  change (algebraMap F K).FaithfullyFlat
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

theorem projection_epi (E : IntermediateField F K) : Epi (projection F K x E) := by
  obtain ⟨_, _⟩ := fieldMap_flat_surjective E K
  have hcomp : fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K := by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  let p := pullback.fst (fieldSpecMap E K) (pullback.fst (fieldSpecMap F E) x)
  let q := pullback.snd (fieldSpecMap E K) (pullback.fst (fieldSpecMap F E) x)
  have hq : Epi q := Flat.epi_of_flat_of_surjective _
  have hp : p ≫ fieldSpecMap E K = q ≫ pullback.fst (fieldSpecMap F E) x :=
    pullback.condition
  let l := pullback.lift p (q ≫ pullback.snd (fieldSpecMap F E) x)
    (show p ≫ fieldSpecMap F K = (q ≫ pullback.snd (fieldSpecMap F E) x) ≫ x by
      rw [← hcomp, ← Category.assoc, hp, Category.assoc, pullback.condition, Category.assoc])
  have hl : l ≫ projection F K x E = q := by
    apply pullback.hom_ext
    · simp only [l, projection, baseProjection, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hp]
    · simp only [l, projection, baseProjection, Category.assoc, pullback.lift_snd]
  constructor
  intro Z f g e
  apply (cancel_epi q).mp
  rw [← hl, Category.assoc, Category.assoc, e]

theorem descend [Algebra.IsAlgebraic F K] [CompactSpace X] [QuasiSeparatedSpace X]
    [LocallyOfFinitePresentation y]
    (a : pullback (fieldSpecMap F K) x ⟶ pullback (fieldSpecMap F K) y)
    (ha : a ≫ pullback.fst _ y = pullback.fst _ x) :
    ∃ (E : IntermediateField F K), FiniteDimensional F E ∧
      ∃ g : pullback (fieldSpecMap F E) x ⟶ pullback (fieldSpecMap F E) y,
        g ≫ pullback.fst _ y = pullback.fst _ x ∧
        projection F K x E ≫ g = a ≫ projection F K y E := by
  let _ (i : (Stage F K)ᵒᵖ) : IsAffine ((diagram F K).obj i) := by
    change IsAffine (Spec (.of i.unop.val))
    infer_instance
  obtain ⟨i, g, h, h'⟩ := descendMorphism (diagram F K) (structureMap F K)
    (cone F K) (limit F K) (fieldSpecMap F K) (compatibility F K) x y a ha
  exact ⟨i.unop.val, i.unop.property, g, h, h'⟩

end
end Q484.Spread.Tower
