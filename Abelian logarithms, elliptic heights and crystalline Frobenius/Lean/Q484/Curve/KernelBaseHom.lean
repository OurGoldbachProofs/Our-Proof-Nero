import Q484.Curve.KernelBaseLimit

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 35000

variable {K : Type} [Field K] {W E : Over (Spec (.of K))} [GrpObj W] [GrpObj E] [IsCommMonObj E]
  (f : W ⟶ E) [IsMonHom f] (L : Type) [Field L] [Algebra K L]
  {T : Over (Spec (.of L))}

variable (g : T ⟶ ambientBase W L)
  (h : g ≫ (Over.pullback (fieldSpecMap K L)).map f = (1 : T ⟶ ambientBase E L))

variable [GrpObj T] [IsMonHom g]

instance kernelBaseLift_isMonHom : IsMonHom (kernelBaseLift f L g h) := by
  haveI : IsMonHom (kernelBaseι f L) := by unfold kernelBaseι; infer_instance
  apply isMonHom_of_additive
  intro S x y
  change (x.toMul * y.toMul) ≫ kernelBaseLift f L g h =
    (x.toMul ≫ kernelBaseLift f L g h) * (y.toMul ≫ kernelBaseLift f L g h)
  apply kernelBase_ext f L
  rw [Category.assoc, kernelBaseLift_ι, MonObj.mul_comp, MonObj.mul_comp,
    Category.assoc, Category.assoc, kernelBaseLift_ι]

include h in
theorem kernelBase_limit :
    ∃! u : T ⟶ ambientBase (schemeKernel f) L, IsMonHom u ∧ u ≫ kernelBaseι f L = g :=
  ⟨kernelBaseLift f L g h, ⟨inferInstance, kernelBaseLift_ι f L g h⟩,
    fun _ hu => kernelBase_ext f L (hu.2.trans (kernelBaseLift_ι f L g h).symm)⟩

end
end Q484.Curve
