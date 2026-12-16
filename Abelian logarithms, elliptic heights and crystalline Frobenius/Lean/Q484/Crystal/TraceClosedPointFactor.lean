import Mathlib

namespace Q484.Crystal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A reduced test scheme factors through a closed immersion whenever
its underlying image is contained in that of the immersion. -/
theorem trace_closed_reduced_factor {X Y Z : Scheme.{u}} [IsReduced Y]
    (o : Z ⟶ X) [IsClosedImmersion o] (P : Y ⟶ X)
    (h : Set.range P ⊆ Set.range o) : ∃ g : Y ⟶ Z, g ≫ o = P := by
  haveI : Surjective (pullback.fst P o) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun y => h ⟨y,rfl⟩
  haveI : IsIso (pullback.fst P o) :=
    isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.fst P o) ≫ pullback.snd P o, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

theorem trace_closed_point_factor {L B : Type u} [Field L] [CommRing B]
    {X : Scheme.{u}} (o : Spec (.of B) ⟶ X) [IsClosedImmersion o]
    (P : Spec (.of L) ⟶ X) (h : Set.range P ⊆ Set.range o) :
    ∃ g : Spec (.of L) ⟶ Spec (.of B), g ≫ o = P :=
  trace_closed_reduced_factor o P h

end Q484.Crystal
