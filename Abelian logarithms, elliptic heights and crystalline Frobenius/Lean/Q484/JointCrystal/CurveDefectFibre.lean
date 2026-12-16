import Q484.JointCrystal.CurveMonHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal

variable {L : Type} [Field L] {G Y T A : Over (Spec (.of L))}
    [GrpObj G] [IsCommMonObj G] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [GrpObj A] [IsCommMonObj A]

noncomputable def curveDefect (f : G ⟶ Y) {U : Over (Spec (.of L))} (x y : U ⟶ G) :
    U ⟶ Y := ((x * y) ≫ f) / ((x ≫ f) * (y ≫ f))

theorem curve_defect_fibre (f : G ⟶ Y) (p : G ⟶ A) [IsMonHom p]
    (i : T ⟶ G) [IsMonHom i] (j : T ⟶ Y) [IsMonHom j]
    (src : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ t, t ≫ i = z)
    (shift : ∀ U (x : U ⟶ G) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ f = (x ≫ f) * (t ≫ j))
    {U : Over (Spec (.of L))} (x y x' y' : U ⟶ G)
    (hx : x ≫ p = x' ≫ p) (hy : y ≫ p = y' ≫ p) :
    curveDefect f x y = curveDefect f x' y' := by
  obtain ⟨s,hs⟩ := src U (x' / x) (by rw [GrpObj.div_comp,hx,div_eq_mul_inv,mul_inv_cancel])
  obtain ⟨t,ht⟩ := src U (y' / y) (by rw [GrpObj.div_comp,hy,div_eq_mul_inv,mul_inv_cancel])
  have ex : x' = x * (s ≫ i) := by rw [hs,mul_comm,div_mul_cancel]
  have ey : y' = y * (t ≫ i) := by rw [ht,mul_comm,div_mul_cancel]
  unfold curveDefect
  rw [ex,ey,mul_mul_mul_comm x (s ≫ i) y (t ≫ i),← MonObj.mul_comp s t i,
    shift,shift,shift,MonObj.mul_comp s t j]
  rw [mul_mul_mul_comm (x ≫ f) (s ≫ j) (y ≫ f) (t ≫ j),
    div_eq_mul_inv, div_eq_mul_inv]
  conv_rhs => rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

end Q484.JointCrystal
