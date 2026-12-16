import Q484.HeightFull.ModelMultiply

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

variable {O I : Type} [CommRing O] {X Y Z : Over (Spec (.of O))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [GrpObj Z] [IsCommMonObj Z]
  (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
  (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))

noncomputable def integralProduct :
    (I → integralPoints Y) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ Z) where
  toFun a := Fan.IsLimit.lift fan (fun s => (a s).toMul)
  invFun z s := Additive.ofMul (z ≫ pr s)
  left_inv a := funext fun s => congrArg Additive.ofMul
    (Fan.IsLimit.fac fan (fun s => (a s).toMul) s)
  right_inv z := by
    apply fan.hom_ext
    rintro ⟨s⟩
    exact Fan.IsLimit.fac fan (fun s => z ≫ pr s) s

noncomputable def integralProjection : integralPoints X →+ (I → integralPoints Y) where
  toFun d s := Additive.ofMul ((d.toMul ≫ π) ≫ pr s)
  map_zero' := by
    funext s
    apply congrArg Additive.ofMul
    change ((1 : Over.mk (𝟙 _) ⟶ X) ≫ π) ≫ pr s = 1
    rw [MonObj.one_comp,MonObj.one_comp]
  map_add' d e := by
    funext s
    apply congrArg Additive.ofMul
    change (((d.toMul * e.toMul) ≫ π) ≫ pr s) =
      ((d.toMul ≫ π) ≫ pr s) * ((e.toMul ≫ π) ≫ pr s)
    rw [MonObj.mul_comp,MonObj.mul_comp]

include fan in
theorem integralProjection_eq (d : integralPoints X) :
    d.toMul ≫ π = integralProduct pr fan (integralProjection π pr d) :=
  ((integralProduct pr fan).apply_symm_apply (d.toMul ≫ π)).symm

include fan in
theorem integralProduct_zero : integralProduct pr fan 0 = 1 := by
  apply fan.hom_ext
  rintro ⟨s⟩
  exact (Fan.IsLimit.fac fan (fun t => ((0 : I → integralPoints Y) t).toMul) s).trans
    (MonObj.one_comp (X := Over.mk (𝟙 (Spec (.of O)))) (pr s)).symm

end Q484.Height
