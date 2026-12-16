import Q484.JointCrystal.CurveMonHom
import Q484.Geometry.AbelianTopology
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry

theorem curve_multiply_hom {L : Type} [Field L] (A : AbelianVariety L) (N : ℕ) :
    IsMonHom (A.multiplication (N : ℤ)) := by
  apply isMonHom_of_additive
  intro U x y
  rw [A.multiplication_apply,A.multiplication_apply,A.multiplication_apply,smul_add] <;> rfl

end Q484.JointCrystal

