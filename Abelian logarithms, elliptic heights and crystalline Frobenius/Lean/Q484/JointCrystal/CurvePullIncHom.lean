import Q484.JointCrystal.CurveKernelInclusions
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry

variable {L : Type} [Field L] {X T G A : Over (Spec (.of L))}
    [GrpObj X] [GrpObj T] [GrpObj G] [GrpObj A]

theorem curve_pull_inc_hom (p : G ⟶ A) (n : A ⟶ A) (u : X ⟶ G) (v : X ⟶ A)
    [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p n)
    (a : T ⟶ G) [IsMonHom a] (i : T ⟶ X) (hi : i ≫ u = a) (hj : i ≫ v = 1) :
    IsMonHom i := by
  apply isMonHom_of_additive
  intro U x y
  change (x.toMul * y.toMul) ≫ i = (x.toMul ≫ i) * (y.toMul ≫ i)
  apply sq.hom_ext
  · rw [Category.assoc,hi,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,hi]
  · rw [Category.assoc,hj,MonObj.comp_one,MonObj.mul_comp,Category.assoc,Category.assoc,
      hj,MonObj.comp_one,MonObj.comp_one,one_mul]

theorem curve_pull_inc_exists (p : G ⟶ A) (n : A ⟶ A) [IsMonHom n] (u : X ⟶ G) (v : X ⟶ A)
    [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p n)
    (a : T ⟶ G) [IsMonHom a] (zero : a ≫ p = 1) :
    ∃ i : T ⟶ X, IsMonHom i ∧ i ≫ u = a ∧ i ≫ v = 1 := by
  obtain ⟨i,hi,hj⟩ := curve_pull_inclusion p n u v sq a zero
  exact ⟨i,curve_pull_inc_hom p n u v sq a i hi hj,hi,hj⟩

end Q484.JointCrystal
