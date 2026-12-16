import Q484.JointCrystal.CurvePullPoints
import Q484.Geometry.AbelianTopology
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout

variable {L : Type} [Field L] {X G : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj G] [IsCommMonObj G]
    (A : AbelianVariety L) (N : ℕ) [IsMonHom (A.multiplication (N : ℤ))]

theorem curve_multiply_points (x : fieldRows A.variety L) :
    mapFieldPoints (A.multiplication (N : ℤ)) x = N • x := by
  apply Additive.toMul.injective
  change x.toMul ≫ A.multiplication (N : ℤ) = _
  rw [A.multiplication_apply, natCast_zsmul]

noncomputable def curveMultiplyPoints (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ))) :
    fieldRows X L ≃+ nPullback N (mapFieldPoints (L := L) p) :=
  curvePullPoints N p (A.multiplication (N : ℤ)) u v sq (curve_multiply_points A N)

end Q484.JointCrystal
