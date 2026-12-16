import Q484.Geometry.Abelian
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

private theorem powerProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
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

variable {K : Type} [Field K] (A : AbelianVariety K) (P : Over (Spec (.of K)))
    {I : Type} [Fintype I] (π : I → (P ⟶ A.variety))
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P π))

include h in
theorem powerProper : IsProper P.hom :=
  powerProperty @IsProper (by intros; infer_instance) π h A.proper

include h in
theorem powerSmooth : Smooth P.hom :=
  powerProperty @Smooth (by intros; infer_instance) π h A.smooth

end Q484.Rank
