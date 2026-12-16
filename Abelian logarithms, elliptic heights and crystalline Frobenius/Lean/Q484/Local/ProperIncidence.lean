import Q484.Local.IncidenceMap
import Q484.Geometry.Abelian
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

private theorem incidencePowerProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderComposition] [W.IsStableUnderBaseChange]
    (hiso : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsIso f], W f) {I : Type} [Finite I] {X P : Over S}
    (π : I → (P ⟶ X)) (h : IsLimit (Fan.mk (f := fun _ : I => X) P π))
    (hX : W X.hom) : W P.hom := by
  let R : ObjectProperty (Over S) := fun Y => W Y.hom
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    change W Z.hom
    have : IsIso e.inv.left := (Over.forget S).map_isIso e.inv
    rw [← Over.w e.inv]
    exact W.comp_mem _ _ (hiso e.inv.left) hY
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, _⟩
    let e : limit F ≅ 𝟙_ (Over S) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) isTerminalTensorUnit F.uniqueFromEmpty
    exact R.prop_of_iso e.symm (hiso (𝟙 S))
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, hF⟩
    let Y := F.obj ⟨WalkingPair.left⟩
    let Z := F.obj ⟨WalkingPair.right⟩
    let e : limit F ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair F)
    apply R.prop_of_iso e.symm
    change W (pullback.fst Y.hom Z.hom ≫ Y.hom)
    exact W.comp_mem _ _ (W.pullback_fst _ _ (hF ⟨WalkingPair.right⟩)) (hF ⟨WalkingPair.left⟩)
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact R.prop_of_isLimit_fan h (fun _ => hX)

variable {K : Type} [Field K] (A : AbelianVariety K)
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety) [IsClosedImmersion j.left]

private theorem properPower (X : Over (Spec (.of K))) [IsProper X.hom] (κ : Type) [Finite κ] :
    IsProper (incidencePower κ X).hom :=
  incidencePowerProperty @IsProper (by intros; infer_instance)
    (Pi.π (fun _ : κ => X)) (productIsProduct (fun _ : κ => X)) inferInstance

theorem incidenceMap_proper (g : ℕ) :
    IsProper (incidenceMap (Fin (g+1)) j).left := by
  have : IsProper E.hom := by rw [← Over.w j]; infer_instance
  let Y := incidencePower (Fin (g+1)) E
  have : IsProper Y.hom := properPower E (Fin (g+1))
  have : IsProper (incidencePower (Fin (g+1)) A.variety).hom :=
    properPower A.variety (Fin (g+1))
  have hprod : (A.variety ⨯ Y).hom =
      (Over.prodLeftIsoPullback A.variety Y).hom ≫
        pullback.fst A.variety.hom Y.hom ≫ A.variety.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  have : IsProper ((incidenceMap (Fin (g+1)) j).left ≫
      (incidencePower (Fin (g+1)) A.variety).hom) := by
    rw [Over.w]
    change IsProper (A.variety ⨯ Y).hom
    rw [hprod]
    infer_instance
  exact IsProper.of_comp _ (incidencePower (Fin (g+1)) A.variety).hom

theorem incidenceMap_isClosedMap (g : ℕ) :
    IsClosedMap (incidenceMap (Fin (g+1)) j).left := by
  have := incidenceMap_proper A j g
  exact (incidenceMap (Fin (g+1)) j).left.isClosedMap

theorem incidenceMap_closure (g : ℕ) :
    closure (Set.range (incidenceMap (Fin (g+1)) j).left) =
      Set.range (incidenceMap (Fin (g+1)) j).left :=
  by
    rw [← Set.image_univ]
    exact ((incidenceMap_isClosedMap A j g) _ isClosed_univ).closure_eq

end Q484.Local
