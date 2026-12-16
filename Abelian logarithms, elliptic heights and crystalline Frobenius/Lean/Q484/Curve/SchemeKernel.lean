import Q484.Geometry.Abelian
import Q484.Geometry.Galois

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {X Y : Over (Spec (.of K))}
  [GrpObj X] [GrpObj Y] (f : X ⟶ Y) [IsMonHom f]

def schemeKernel : Over (Spec (.of K)) :=
  Limits.pullback f (1 : fieldSource K ⟶ Y)

def schemeKernelι : schemeKernel f ⟶ X :=
  Limits.pullback.fst f (1 : fieldSource K ⟶ Y)

instance schemeKernel_closed [IsSeparated Y.hom] :
    IsClosedImmersion (schemeKernelι f).left := by
  let z : fieldSource K ⟶ Y := 1
  have hz : IsClosedImmersion (z.left ≫ Y.hom) := by
    rw [Over.w]
    change IsClosedImmersion (𝟙 (Spec (.of K)))
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback f z).map (Over.forget _)).flip
    (IsClosedImmersion.of_comp z.left Y.hom)

instance schemeKernel_proper [IsProper X.hom] [IsSeparated Y.hom] :
    IsProper (schemeKernel f).hom := by
  rw [← Over.w (schemeKernelι f)]
  infer_instance

@[simp] theorem schemeKernel_comp : schemeKernelι f ≫ f = 1 := by
  unfold schemeKernelι schemeKernel
  rw [Limits.pullback.condition, MonObj.comp_one]

theorem schemeKernel_ext {T : Over (Spec (.of K))} {u v : T ⟶ schemeKernel f}
    (h : u ≫ schemeKernelι f = v ≫ schemeKernelι f) : u = v := by
  apply Limits.pullback.hom_ext
  · exact h
  · have uniq (a b : T ⟶ fieldSource K) : a = b := by
      apply Over.OverMorphism.ext
      have ha : a.left ≫ 𝟙 _ = T.hom := Over.w a
      have hb : b.left ≫ 𝟙 _ = T.hom := Over.w b
      simpa using ha.trans hb.symm
    exact uniq _ _

def schemeKernelLift {T : Over (Spec (.of K))} (x : T ⟶ X) (h : x ≫ f = 1) :
    T ⟶ schemeKernel f :=
  Limits.pullback.lift x (Over.homMk T.hom (Category.comp_id _) : T ⟶ fieldSource K)
    (by rw [h, MonObj.comp_one])

@[simp] theorem schemeKernelLift_ι {T : Over (Spec (.of K))} (x : T ⟶ X) (h : x ≫ f = 1) :
    schemeKernelLift f x h ≫ schemeKernelι f = x :=
  Limits.pullback.lift_fst _ _ _

private def kernelUnit : 𝟙_ (Over (Spec (.of K))) ⟶ schemeKernel f :=
  schemeKernelLift f 1 (MonObj.one_comp f)

private def kernelProduct : schemeKernel f ⊗ schemeKernel f ⟶ schemeKernel f :=
  schemeKernelLift f ((fst _ _ ≫ schemeKernelι f) * (snd _ _ ≫ schemeKernelι f))
    (by simp [MonObj.mul_comp])

private def kernelInverse : schemeKernel f ⟶ schemeKernel f :=
  schemeKernelLift f (schemeKernelι f)⁻¹ (by
    change IsMonHom.monoidHom f _ (schemeKernelι f)⁻¹ = 1
    rw [map_inv, show IsMonHom.monoidHom f _ (schemeKernelι f) = 1 from schemeKernel_comp f,
      inv_one])

set_option maxHeartbeats 900000 in
instance schemeKernelGroup : GrpObj (schemeKernel f) where
  one := kernelUnit f
  mul := kernelProduct f
  inv := kernelInverse f
  one_mul := by
    apply schemeKernel_ext f
    simp [kernelUnit, kernelProduct, MonObj.comp_mul, leftUnitor_hom]
  mul_one := by
    apply schemeKernel_ext f
    simp [kernelUnit, kernelProduct, MonObj.comp_mul, rightUnitor_hom]
  mul_assoc := by
    apply schemeKernel_ext f
    simp [kernelProduct, MonObj.comp_mul, _root_.mul_assoc]
  left_inv := by
    apply schemeKernel_ext f
    simp [kernelUnit, kernelProduct, kernelInverse, MonObj.comp_mul]
  right_inv := by
    apply schemeKernel_ext f
    simp [kernelUnit, kernelProduct, kernelInverse, MonObj.comp_mul]

instance schemeKernelComm [IsCommMonObj X] : IsCommMonObj (schemeKernel f) where
  mul_comm := by
    apply schemeKernel_ext f
    change (_ ≫ kernelProduct f) ≫ schemeKernelι f = kernelProduct f ≫ schemeKernelι f
    simp [kernelProduct, MonObj.comp_mul, _root_.mul_comm]

instance schemeKernelι_isMonHom : IsMonHom (schemeKernelι f) where
  one_hom := by
    change kernelUnit f ≫ schemeKernelι f = _
    rw [MonObj.one_eq_one]
    exact schemeKernelLift_ι _ _ _
  mul_hom := by
    change kernelProduct f ≫ schemeKernelι f = _
    rw [MonObj.mul_eq_mul, MonObj.comp_mul]
    simp [kernelProduct]

variable (L : Type) [Field L] [Algebra K L]

def schemeKernelEquiv :
    schemePoints (schemeKernel f) (Over.mk (fieldSpecMap K L)) ≃+
      (mapFieldPoints (L := L) f).ker where
  toFun x := ⟨mapFieldPoints (schemeKernelι f) x, by
    apply AddMonoidHom.mem_ker.mpr
    apply Additive.toMul.injective
    change (x.toMul ≫ schemeKernelι f) ≫ f = 1
    rw [Category.assoc, schemeKernel_comp, MonObj.comp_one]⟩
  invFun y := Additive.ofMul (schemeKernelLift f y.val.toMul
    (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp y.property)))
  left_inv x := by
    apply Additive.toMul.injective
    apply schemeKernel_ext f
    exact schemeKernelLift_ι f (x.toMul ≫ schemeKernelι f)
      (by rw [Category.assoc, schemeKernel_comp, MonObj.comp_one])
  right_inv y := by
    apply Subtype.ext
    apply Additive.toMul.injective
    exact schemeKernelLift_ι f y.val.toMul
      (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp y.property))
  map_add' x y := Subtype.ext (map_add (mapFieldPoints (schemeKernelι f)) x y)

theorem schemeKernelEquiv_smul (σ : L ≃ₐ[K] L)
    (x : schemePoints (schemeKernel f) (Over.mk (fieldSpecMap K L))) :
    (schemeKernelEquiv f L (σ • x)).val = σ • (schemeKernelEquiv f L x).val :=
  mapFieldPoints_smul (schemeKernelι f) σ x

end
end Q484.Curve
