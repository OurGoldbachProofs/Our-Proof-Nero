import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.VectorExtension
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K}
    (E F : VectorExtension A) (f : E.total ⟶ F.total) [IsMonHom f]
    (hf : f ≫ F.projection = E.projection)

private def kernelImage (T : Over (Spec (.of K))) :
    (Fin E.degree → Γ(T.left, ⊤)) →+ schemePoints F.total T :=
  (show schemePoints E.total T →+ schemePoints F.total T from
    { toFun := fun x => Additive.ofMul (x.toMul ≫ f)
      map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := T) f)
      map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f) }).comp
        (E.kernel T)

include hf in
private theorem kernelImage_mem (T : Over (Spec (.of K))) (v : Fin E.degree → Γ(T.left, ⊤)) :
    E.kernelImage F f T v ∈ (F.kernel T).range := by
  apply (F.exactness T _).mp
  change Additive.ofMul (((E.kernel T v).toMul ≫ f) ≫ F.projection) = 0
  rw [Category.assoc, hf]
  exact (E.exactness T _).mpr ⟨v, rfl⟩

def kernelMap (T : Over (Spec (.of K))) :
    (Fin E.degree → Γ(T.left, ⊤)) →+ (Fin F.degree → Γ(T.left, ⊤)) where
  toFun v := Classical.choose (E.kernelImage_mem F f hf T v)
  map_zero' := by
    apply F.faithful T
    rw [Classical.choose_spec (E.kernelImage_mem F f hf T 0), map_zero, map_zero]
  map_add' v w := by
    apply F.faithful T
    rw [Classical.choose_spec (E.kernelImage_mem F f hf T (v + w)), map_add, map_add,
      Classical.choose_spec (E.kernelImage_mem F f hf T v),
      Classical.choose_spec (E.kernelImage_mem F f hf T w)]

theorem kernelMap_spec (T : Over (Spec (.of K))) (v : Fin E.degree → Γ(T.left, ⊤)) :
    F.kernel T (E.kernelMap F f hf T v) = Additive.ofMul ((E.kernel T v).toMul ≫ f) :=
  Classical.choose_spec (E.kernelImage_mem F f hf T v)

theorem kernelMap_natural {T U : Over (Spec (.of K))} (g : U ⟶ T)
    (v : Fin E.degree → Γ(T.left, ⊤)) :
    E.kernelMap F f hf U (fun i => g.left.appTop (v i)) =
      fun i => g.left.appTop (E.kernelMap F f hf T v i) := by
  apply F.faithful U
  rw [E.kernelMap_spec, ← E.natural, ← F.natural, E.kernelMap_spec]
  exact congrArg Additive.ofMul (Category.assoc g (E.kernel T v).toMul f)

end
end Q484.Geometry.VectorExtension
