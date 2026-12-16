import Q484.Geometry.ExtensionClasses
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.VectorExtension
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} {E F : VectorExtension A}
    (f g : arrows E F)

def arrowDifference : E.total ⟶ F.total := f.val / g.val

theorem arrowDifference_eq_one_iff : arrowDifference f g = 1 ↔ f = g := by
  rw [arrowDifference, div_eq_one]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private def arrowOnPoints (T : Over (Spec (.of K))) :
    schemePoints E.total T →+ schemePoints F.total T :=
  letI : IsMonHom f.val := f.property.1
  { toFun := fun x => Additive.ofMul (x.toMul ≫ f.val)
    map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := T) f.val)
    map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f.val) }

private theorem difference_apply {T : Over (Spec (.of K))} (a : T ⟶ E.total) :
    Additive.ofMul (a ≫ arrowDifference f g) =
      arrowOnPoints f T (Additive.ofMul a) - arrowOnPoints g T (Additive.ofMul a) :=
  map_sub (restrictPoints F.total a) (Additive.ofMul f.val) (Additive.ofMul g.val)

theorem arrowDifference_project : arrowDifference f g ≫ F.projection = 1 := by
  have h := map_sub (F.project E.total) (Additive.ofMul f.val) (Additive.ofMul g.val)
  change Additive.ofMul (arrowDifference f g ≫ F.projection) =
    Additive.ofMul (f.val ≫ F.projection) - Additive.ofMul (g.val ≫ F.projection) at h
  rw [f.property.2, g.property.2, sub_self] at h
  exact congrArg Additive.toMul h

theorem origin_arrowDifference : E.origin ≫ arrowDifference f g = 1 := by
  have h := difference_apply f g E.origin
  change Additive.ofMul (E.origin ≫ arrowDifference f g) =
    arrowOnPoints f (fieldSource K) 0 - arrowOnPoints g (fieldSource K) 0 at h
  rw [map_zero, map_zero, sub_self] at h
  exact congrArg Additive.toMul h

/-- Agreement on the kernel makes the difference constant along every
scheme-valued fiber, including for nonreduced test schemes. -/
theorem arrowDifference_fiber (h : ∀ T v,
    (E.kernel T v).toMul ≫ f.val = (E.kernel T v).toMul ≫ g.val)
    (T : Over (Spec (.of K))) (a b : T ⟶ E.total)
    (hab : a ≫ E.projection = b ≫ E.projection) :
    a ≫ arrowDifference f g = b ≫ arrowDifference f g := by
  have hk : Additive.ofMul a - Additive.ofMul b ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker, map_sub]
    change Additive.ofMul (a ≫ E.projection) - Additive.ofMul (b ≫ E.projection) = 0
    rw [hab, sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v, hv⟩ := hk
  have he : arrowOnPoints f T (E.kernel T v) = arrowOnPoints g T (E.kernel T v) :=
    congrArg Additive.ofMul (h T v)
  rw [hv, map_sub, map_sub] at he
  apply Additive.ofMul.injective
  rw [difference_apply, difference_apply]
  rw [← sub_eq_zero]
  calc
    _ = (arrowOnPoints f T (Additive.ofMul a) - arrowOnPoints f T (Additive.ofMul b)) -
        (arrowOnPoints g T (Additive.ofMul a) - arrowOnPoints g T (Additive.ofMul b)) := by abel
    _ = 0 := sub_eq_zero.mpr he

end
end Q484.Geometry.VectorExtension
