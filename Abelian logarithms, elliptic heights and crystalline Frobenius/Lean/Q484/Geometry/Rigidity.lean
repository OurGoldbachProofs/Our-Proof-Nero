import Q484.Geometry.ExtensionDescent
import Q484.Geometry.ArrowDifference
import Q484.Geometry.KernelConstant
import Q484.Geometry.BostPushout

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] {A : AbelianVariety K}

theorem rigidity_of_constants
    (hc : ∀ x : Γ(A.variety.left, ⊤), ∃ k : K, x = baseConstant A.variety k)
    (E F : VectorExtension A) (f g : arrows E F)
    (h : ∀ T v, (E.kernel T v).toMul ≫ f.val = (E.kernel T v).toMul ≫ g.val) :
    f = g := by
  obtain ⟨u,hu⟩ := E.descend_projection (arrowDifference f g) (arrowDifference_fiber f g h)
  have hp : u ≫ F.projection = 1 := by
    apply E.projection_cancel
    rw [← Category.assoc, hu, arrowDifference_project, MonObj.comp_one]
  have he : E.origin ≫ E.projection = A.origin :=
    congrArg Additive.toMul (map_zero (E.project (fieldSource K)))
  have hz : A.origin ≫ u = 1 := by
    rw [← he, Category.assoc, hu, origin_arrowDifference]
  apply (arrowDifference_eq_one_iff f g).mp
  rw [← hu, F.kernel_constant u hp hz hc, MonObj.comp_one]

end Q484.Geometry.VectorExtension
