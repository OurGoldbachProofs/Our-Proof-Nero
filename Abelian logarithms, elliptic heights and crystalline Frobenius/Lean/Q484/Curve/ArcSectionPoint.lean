import Q484.Curve.BasicOpenAnalytic
import Q484.Geometry.AffineEval
import Q484.Geometry.Points

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false

variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]
    {X : Over (Spec (.of F))} (U : X.left.Opens) (hU : IsAffineOpen U)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)

theorem arcSectionPoint :
    basicChartPoint (ambientEval U x hx) ≫
      Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := X) U hU) = x := by
  apply Over.OverMorphism.ext
  exact ambientEval_fromSpec U x hx hU

include hU in
theorem arcSectionPoint_not_descend
    (hn : ¬ ∃ y : fieldSource F ⟶ X, fieldPointArrow F L ≫ y = x) :
    ¬ ∃ e : Γ(X.left,U) →ₐ[F] F, ∀ a, ambientEval U x hx a = algebraMap F L (e a) := by
  rintro ⟨e,he⟩
  let a := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hU.fromSpec
  have ha : a ≫ X.hom = 𝟙 _ := by
    unfold a
    rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hU, ← Spec.map_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    ext b
    exact e.commutes b
  apply hn
  refine ⟨Over.homMk a ha,?_⟩
  apply Over.OverMorphism.ext
  change fieldSpecMap F L ≫ a = x.left
  unfold a fieldSpecMap
  rw [← Category.assoc, ← Spec.map_comp, ← ambientEval_fromSpec U x hx hU]
  apply congrArg (fun k => Spec.map k ≫ hU.fromSpec)
  ext t
  exact (he t).symm

end Q484.Curve
