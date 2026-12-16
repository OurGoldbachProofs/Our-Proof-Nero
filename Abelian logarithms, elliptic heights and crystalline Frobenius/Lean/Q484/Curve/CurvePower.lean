import Q484.Curve.CurvePowerIrreducible
import Q484.Curve.BinaryReduced
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem curve_power {F : Type} [Field F] [IsAlgClosed F]
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [AlgebraicGeometry.IsIntegral X.left] (g : ℕ) :
    ∃ (Y : Over (Spec (.of F))) (π : Fin g → (Y ⟶ X)),
      LocallyOfFiniteType Y.hom ∧ AlgebraicGeometry.IsIntegral Y.left ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin g => X) Y π)) := by
  let S := Spec (.of F)
  let R : ObjectProperty (Over S) := fun Y =>
    LocallyOfFiniteType Y.hom ∧ AlgebraicGeometry.IsIntegral Y.left
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    change LocallyOfFiniteType Y.hom ∧ AlgebraicGeometry.IsIntegral Y.left at hY
    obtain ⟨h₁,h₂⟩ := hY
    have : IsIso e.inv.left := (Over.forget S).map_isIso e.inv
    have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
    constructor
    · change LocallyOfFiniteType Z.hom
      rw [← Over.w e.inv]
      infer_instance
    · have : IrreducibleSpace Z.left :=
        e.hom.left.surjective.irreducibleSpace e.hom.left.continuous
      have := isReduced_of_isOpenImmersion e.inv.left
      exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨D,_⟩
    let e : limit D ≅ 𝟙_ (Over S) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit D) isTerminalTensorUnit D.uniqueFromEmpty
    apply R.prop_of_iso e.symm
    change LocallyOfFiniteType (𝟙 (Spec (.of F))) ∧ AlgebraicGeometry.IsIntegral (Spec (.of F))
    exact ⟨inferInstance,inferInstance⟩
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨D,hD⟩
    let Y := D.obj ⟨WalkingPair.left⟩
    let Z := D.obj ⟨WalkingPair.right⟩
    let e : limit D ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit D) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair D)
    apply R.prop_of_iso e.symm
    have hY : LocallyOfFiniteType Y.hom ∧ AlgebraicGeometry.IsIntegral Y.left := hD ⟨WalkingPair.left⟩
    have hZ : LocallyOfFiniteType Z.hom ∧ AlgebraicGeometry.IsIntegral Z.left := hD ⟨WalkingPair.right⟩
    obtain ⟨h₁,h₂⟩ := hY
    obtain ⟨h₃,h₄⟩ := hZ
    constructor
    · change LocallyOfFiniteType (pullback.fst Y.hom Z.hom ≫ Y.hom)
      infer_instance
    · have : IrreducibleSpace (Y ⊗ Z).left := binary_irreducible Y Z
      have : AlgebraicGeometry.IsReduced (Y ⊗ Z).left := binary_reduced Y Z
      exact isIntegral_of_irreducibleSpace_of_isReduced (Y ⊗ Z).left
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  let f := fun _ : Fin g => X
  have h : IsLimit (Fan.mk (f := f) (∏ᶜ f) (Limits.Pi.π f)) := productIsProduct f
  have hr : R (∏ᶜ f) := R.prop_of_isLimit_fan h (fun _ => ⟨inferInstance,inferInstance⟩)
  exact ⟨_,_,hr.1,hr.2,⟨h⟩⟩

end Q484.Curve
