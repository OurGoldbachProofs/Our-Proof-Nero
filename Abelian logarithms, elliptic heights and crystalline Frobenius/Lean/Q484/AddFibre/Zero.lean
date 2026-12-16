import Q484.AddFibre.Generators
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.AddFibre
noncomputable section
attribute [local instance] sectionAlgebra
variable {K : Type} [Field K] {Q T U A : Over (Spec (.of K))}

abbrev zeroMap (Q : Over (Spec (.of K))) : Q ⟶ fieldSource K :=
  Over.homMk Q.hom (Category.comp_id _)

theorem zero_fibre_eq [GrpObj A] {x z : T ⟶ A} {y : T ⟶ U} {f : U ⟶ A}
    {e : fieldSource K ⟶ U} (he : e ≫ f = 1) (h : x * (y ≫ f) = z)
    (q : Q ⟶ T) (hq : q ≫ y = zeroMap Q ≫ e) :
    q ≫ x = q ≫ z := by
  rw [← h, MonObj.comp_mul, ← Category.assoc, hq, Category.assoc, he,
    MonObj.comp_one, mul_one]

theorem zero_fibre_section {y : T ⟶ U} {e : fieldSource K ⟶ U} (q : Q ⟶ T)
    (hq : q ≫ y = zeroMap Q ≫ e) (s : Γ(U.left, ⊤)) :
    q.left.appTop (y.left.appTop s) =
      algebraMap K Γ(Q.left, ⊤) ((Scheme.ΓSpecIso (.of K)).hom (e.left.appTop s)) := by
  have hg : q.left ≫ y.left = Q.hom ≫ e.left :=
    congrArg (fun t : Q ⟶ U => t.left) hq
  have ha : y.left.appTop ≫ q.left.appTop = e.left.appTop ≫ Q.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, hg, Scheme.Hom.comp_appTop]
  rw [algebraMap_top]
  refine (ConcreteCategory.congr_hom ha s).trans ?_
  exact congrArg (fun t => Q.hom.appTop t)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id (e.left.appTop s)).symm

end
end Q484.AddFibre
