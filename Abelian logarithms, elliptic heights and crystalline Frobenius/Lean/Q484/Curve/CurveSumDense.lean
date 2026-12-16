import Q484.Curve.TranslatedSumDense
import Q484.Curve.CurveIrreducible

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {F : Type} [Field F] [IsAlgClosed F]
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
    (A : AbelianVariety F) (morph : X ⟶ A.variety)

theorem curve_sum_dense {g : ℕ}
    (hg : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : A.points) - Additive.ofMul (z.2 ≫ morph)) : Set A.points))
    (C : A.parameters (Fin g)) (good : A.goodParameters C) :
    Dense (Set.range (fun v : Fin g → (fieldSource F ⟶ X) =>
      ∑ i, (Additive.ofMul (v i ≫ morph) : A.points))) := by
  obtain ⟨x,_⟩ := (curve_points_irreducible X).nonempty
  exact translatedSumDense A (fun y => Additive.ofMul (y ≫ morph)) x hg
    (curve_image_irreducible X A morph) C good

end Q484.Curve

