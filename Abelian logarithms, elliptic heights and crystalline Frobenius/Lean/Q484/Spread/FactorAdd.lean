import Q484.Spread.GroupExtensionPoints
import Q484.Spread.Intermediate

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  (M : Model X Y) (hm : M.respectsAdd) (E : IntermediateField F K)

def fieldFactorIso :
    Over.mk (fieldSpecMap F K) ≅
      (Over.map (fieldSpecMap F E)).obj (Over.mk (fieldSpecMap E K)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K
    rw [Category.id_comp]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl)

def contractPoints :
    schemePoints (baseChange E X) (Over.mk (fieldSpecMap E K)) →+
      schemePoints X (Over.mk (fieldSpecMap F K)) :=
  (restrictPoints X (fieldFactorIso E).hom).comp
    (baseChangePoints (fieldSpecMap F E) X (Over.mk (fieldSpecMap E K))).symm.toAddMonoidHom

theorem contract_injective :
    Function.Injective (contractPoints (X := X) E) :=
  (restrictPoints_injective X (fieldFactorIso E).hom).comp
    (baseChangePoints (fieldSpecMap F E) X (Over.mk (fieldSpecMap E K))).symm.injective

variable (R : Model (baseChange E X) Y)
  (hR : R.proj ≫ (baseChangeModel E X).proj = M.proj)

include hR in
theorem contract_down (y : fieldSource K ⟶ Y) :
    contractPoints E (Additive.ofMul (R.down y)) = Additive.ofMul (M.down y) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (y.left ≫ R.proj) ≫ pullback.fst X.hom (fieldSpecMap F E) =
    y.left ≫ M.proj
  change R.proj ≫ 𝟙 _ ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj at hR
  rw [Category.id_comp] at hR
  rw [Category.id_comp, Category.assoc, hR]

include hR hm in
theorem factor_respectsAdd : R.respectsAdd := by
  intro y z
  apply Additive.ofMul.injective
  apply contract_injective E
  change contractPoints E (Additive.ofMul (R.down (y + z).toMul)) =
    contractPoints E (Additive.ofMul (R.down y.toMul) + Additive.ofMul (R.down z.toMul))
  rw [map_add (contractPoints (X := X) E), contract_down M E R hR, contract_down M E R hR, contract_down M E R hR]
  exact congrArg Additive.ofMul (hm y z)

end
end Q484.Spread

