import Q484.Spread.LawModel
import Q484.Spread.Group

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (K : Type) {F : Type} [Field K] [Field F] [Algebra F K]

theorem fieldReflectsIso :
    (Over.pullback (fieldSpecMap F K)).ReflectsIsomorphisms := by
  constructor
  intro X Y p hp
  let q := (Over.pullback (fieldSpecMap F K)).map p
  have hq : IsIso q.left := (Over.forget _).map_isIso q
  have h : (baseChangeModel K X).proj = pullback.fst X.hom (fieldSpecMap F K) :=
    Category.id_comp _
  have h' : (baseChangeModel K Y).proj = pullback.fst Y.hom (fieldSpecMap F K) :=
    Category.id_comp _
  have hc : q.left ≫ (baseChangeModel K Y).proj = (baseChangeModel K X).proj ≫ p.left := by
    rw [h, h']
    exact pullback.lift_fst _ _ _
  have hi : IsIso ((Over.forget _).map p) :=
    (baseChangeModel K X).descend_map (baseChangeModel K Y) p q hc
      (MorphismProperty.isomorphisms Scheme) hq
  exact isIso_of_reflects_iso p (Over.forget _)

theorem reflectSquare {P X Y Z : Over (Spec (.of F))}
    (a : P ⟶ X) (b : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsPullback ((Over.pullback (fieldSpecMap F K)).map a)
      ((Over.pullback (fieldSpecMap F K)).map b)
      ((Over.pullback (fieldSpecMap F K)).map f)
      ((Over.pullback (fieldSpecMap F K)).map g)) : IsPullback a b f g := by
  letI := fieldReflectsIso (F := F) K
  letI := reflectsLimit_of_reflectsIsomorphisms (cospan f g)
    (Over.pullback (fieldSpecMap F K))
  apply h.of_map (Over.pullback (fieldSpecMap F K))
  apply Model.field_pullback_injective (K := K) P
  simpa only [Functor.map_comp] using h.w

end Q484.Spread
