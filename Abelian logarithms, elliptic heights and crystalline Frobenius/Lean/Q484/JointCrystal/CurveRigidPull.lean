import Q484.JointCrystal.CurveRigidifiedHom
import Q484.JointCrystal.CurvePullIncHom
import Q484.JointCrystal.CurveRigidProduct
import Q484.JointCrystal.CurveComparisonPoints

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
attribute [local instance] curve_multiply_hom

variable {L : Type} [Field L] {G X Y T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L) (N : ℕ)
    (p : G ⟶ A.variety) [IsMonHom p] (r : Y ⟶ A.variety) [IsMonHom r]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (sections : curveHasSections p)
    (a : T ⟶ G) [IsMonHom a] (i : T ⟶ X) (j : T ⟶ Y) [IsMonHom j] [Mono j]
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ t, t ≫ a = z)
    (hi : i ≫ u = a) (hj : i ≫ v = 1)
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ t, t ≫ j = z)
    (e : X ≅ Y) (he : e.hom ≫ r = v)
    (shift : ∀ U (x : U ⟶ X) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ e.hom = (x ≫ e.hom) * (t ≫ j))
    (norm : (1 : fieldSource L ⟶ X) ≫ e.hom = 1)

include sq sections ka hi hj dst he shift norm in
theorem curve_rigid_pull :
    IsMonHom e.hom ∧
    ∃ φ : nPullback N (mapFieldPoints (L := L) p) ≃+ fieldRows Y L,
      ∀ x, mapFieldPoints r (φ x) = nPullbackPr N (mapFieldPoints p) x := by
  letI := curve_pull_inc_hom p (A.multiplication (N : ℤ)) u v sq a i hi hj
  have h := curve_rigidified_hom e.hom v r he i j
    (curve_pull_kernel A p _ u v sq a ka i hi hj) dst (sections.pullback sq) shift norm
    (curve_product_rigid A T)
  letI := h
  exact ⟨h,curveComparisonPoints A N p u v sq e,curve_comparison_base A N p u v sq e r he⟩

end Q484.JointCrystal

