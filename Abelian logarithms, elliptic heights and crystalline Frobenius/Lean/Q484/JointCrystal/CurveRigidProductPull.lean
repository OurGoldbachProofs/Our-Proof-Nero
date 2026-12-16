import Q484.JointCrystal.CurveRigidPull
import Q484.JointCrystal.CurveProductExact

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
attribute [local instance] curve_multiply_hom

variable {L : Type} [Field L] {G X T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X]
    [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L) (N : ℕ)
    [GrpObj (A.variety ⨯ T)] [IsCommMonObj (A.variety ⨯ T)]
    [IsMonHom (prod.fst : A.variety ⨯ T ⟶ A.variety)]
    [IsMonHom (prod.snd : A.variety ⨯ T ⟶ T)]
    (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (sections : curveHasSections p)
    (a : T ⟶ G) [IsMonHom a] (i : T ⟶ X)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ t, t ≫ a = z)
    (hi : i ≫ u = a) (hj : i ≫ v = 1)
    (e : X ≅ A.variety ⨯ T) (he : e.hom ≫ prod.fst = v)
    (shift : ∀ U (x : U ⟶ X) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ e.hom = (x ≫ e.hom) * (t ≫ prod.lift (1 : T ⟶ A.variety) (𝟙 T)))
    (norm : (1 : fieldSource L ⟶ X) ≫ e.hom = 1)

include sq sections ka hi hj he shift norm in
theorem curve_rigid_product_pull :
    IsMonHom e.hom ∧ prod.lift (1 : T ⟶ A.variety) (𝟙 T) ≫ e.inv ≫ u = a := by
  letI := curve_product_mono A.variety T
  letI := curve_product_inc_hom A.variety T
  have h := (curve_rigid_pull A N p prod.fst u v sq sections a i
    (prod.lift (1 : T ⟶ A.variety) (𝟙 T)) ka hi hj (curve_product_exact A.variety T)
    e he shift norm).1
  letI := h
  have hz := shift T 1 (𝟙 T)
  rw [Category.id_comp,one_mul,MonObj.one_comp,one_mul,Category.id_comp] at hz
  exact ⟨h,by rw [← hz,Category.assoc,e.hom_inv_id_assoc,hi]⟩

end Q484.JointCrystal
