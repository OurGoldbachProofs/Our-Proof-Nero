import Q484.Spread.ChartStalk
import Q484.Local.TangentPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.Spread
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  (π : Y.left ⟶ X.left) (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

theorem localPull_fromSpecStalk :
    Spec.map (CommRingCat.ofHom (localPull π h₀)) ≫ X.left.fromSpecStalk (pointSupport X e) =
      Y.left.fromSpecStalk (pointSupport Y d) ≫ π := by
  change Spec.map ((X.left.presheaf.stalkCongr (.of_eq (support_pull π e d h₀).symm)).hom ≫
    π.stalkMap (pointSupport Y d)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom]
  refine Eq.trans (congrArg (fun f => Spec.map (π.stalkMap (pointSupport Y d)) ≫ f)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X.left)
      (x := π (pointSupport Y d)) (y := pointSupport X e)
      (specializes_of_eq (support_pull π e d h₀)))) ?_
  exact Scheme.SpecMap_stalkMap_fromSpecStalk π

theorem tangentPoint_proj (w : lieSpace Y d) :
    tangentPoint w ≫ π =
      Spec.map (CommRingCat.ofHom (localPull π h₀) ≫ CommRingCat.ofHom (lieDualPoint w)) ≫
        X.left.fromSpecStalk (pointSupport X e) := by
  rw [Spec.map_comp, Category.assoc, localPull_fromSpecStalk]
  unfold tangentPoint
  rw [Category.assoc]

end
end Q484.Spread
