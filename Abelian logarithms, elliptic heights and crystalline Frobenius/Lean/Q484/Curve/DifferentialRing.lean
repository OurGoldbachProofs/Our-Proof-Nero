import Q484.Curve.EtaleDifferential

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (A B C : AbelianVariety K)

theorem factorDifferential_point (f : A.variety ⟶ B.variety) [IsMonHom f]
    (v : lieSpace A.variety A.origin) :
    invariantTangent (factorDifferential B A f v) = invariantTangent v ≫ f :=
  Over.OverMorphism.ext (TraceTangent.projected_exists B.variety A.variety B.origin A.origin f
    (MonObj.one_comp (X := fieldSource K) f) v).choose_spec

private theorem tangent_inj :
    Function.Injective (invariantTangent (A := B.variety) (e := B.origin)) :=
  fun _ _ e => tangentPoint_injective (congrArg (fun a : dualFieldSource K ⟶ B.variety => a.left) e)

theorem factorDifferential_add (f g : A.variety ⟶ B.variety)
    [IsMonHom f] [IsMonHom g] [IsMonHom (f * g)] :
    factorDifferential B A (f * g) = factorDifferential B A f + factorDifferential B A g := by
  apply LinearMap.ext
  intro v
  apply tangent_inj B
  rw [LinearMap.add_apply,tangent_lift_add B,factorDifferential_point,
    factorDifferential_point,factorDifferential_point,MonObj.comp_mul]

theorem factorDifferential_comp (f : A.variety ⟶ B.variety) (g : B.variety ⟶ C.variety)
    [IsMonHom f] [IsMonHom g] :
    factorDifferential C A (f ≫ g) = (factorDifferential C B g).comp (factorDifferential B A f) := by
  apply LinearMap.ext
  intro v
  apply tangent_inj C
  rw [LinearMap.comp_apply,factorDifferential_point,factorDifferential_point,
    factorDifferential_point,Category.assoc]

theorem factorDifferential_id :
    factorDifferential A A (𝟙 A.variety) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply tangent_inj A
  rw [factorDifferential_point,Category.comp_id,LinearMap.id_apply]

theorem factorDifferential_zero [IsMonHom (1 : A.variety ⟶ B.variety)] :
    factorDifferential B A (1 : A.variety ⟶ B.variety) = 0 := by
  apply LinearMap.ext
  intro v
  apply tangent_inj B
  rw [factorDifferential_point,MonObj.comp_one,LinearMap.zero_apply]
  exact (Over.OverMorphism.ext (tangentPoint_zero_vector B) :
    invariantTangent (0 : lieSpace B.variety B.origin) = 1).symm

end
end Q484.Curve
