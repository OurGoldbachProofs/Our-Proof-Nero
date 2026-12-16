import Q484.Geometry.ProperFunctions
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry

theorem curve_affine_rigid {L : Type} [Field L] (A : AbelianVariety L)
    (T : Over (Spec (.of L))) [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (t : A.variety ⟶ T) (h : (1 : fieldSource L ⟶ A.variety) ≫ t = 1) : t = 1 := by
  let o := (1 : fieldSource L ⟶ A.variety)
  let u := (1 : A.variety ⟶ T)
  have ho : o ≫ t = o ≫ u := by
    unfold o u
    rw [h, MonObj.comp_one]
  have hi : Function.Injective o.left.appTop := by
    intro x y he
    obtain ⟨a,rfl⟩ := A.global_constant x
    obtain ⟨b,rfl⟩ := A.global_constant y
    change (o.left ≫ A.variety.hom).appTop ((Scheme.ΓSpecIso (.of L)).inv a) =
      (o.left ≫ A.variety.hom).appTop ((Scheme.ΓSpecIso (.of L)).inv b) at he
    rw [show o.left ≫ A.variety.hom = 𝟙 (Spec (.of L)) from Over.w o] at he
    exact congrArg A.variety.hom.appTop he
  have ht : t.left.appTop = u.left.appTop := by
    apply ConcreteCategory.hom_ext
    intro z
    apply hi
    exact congrArg (fun f : fieldSource L ⟶ T => f.left.appTop z) ho
  apply Over.OverMorphism.ext
  change t.left = u.left
  apply (cancel_mono T.left.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality,Scheme.toSpecΓ_naturality,ht]

end Q484.JointCrystal

