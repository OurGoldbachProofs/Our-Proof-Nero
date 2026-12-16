import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal

variable {K : Type} [Field K] {X T Y : Over (Spec (.of K))}
  [GrpObj X] [GrpObj T] [GrpObj Y] [IsCommMonObj Y]

set_option backward.isDefEq.respectTransparency false in
theorem curve_mon_hom_mul (g h : X ⟶ Y) [IsMonHom g] [IsMonHom h] :
    IsMonHom (g * h) := by
  change IsMonHom (CartesianMonoidalCategory.lift g h ≫ μ[Y])
  infer_instance

theorem curve_mon_hom_baer (g : X ⟶ Y) (δ : X ⟶ T) (j : T ⟶ Y)
    [IsMonHom g] [IsMonHom δ] [IsMonHom j] :
    IsMonHom (δ ≫ j) ∧ IsMonHom (g * (δ ≫ j)) :=
  ⟨inferInstance, curve_mon_hom_mul g (δ ≫ j)⟩

end Q484.JointCrystal
