import Q484.Geometry.EtalePointRing
import Q484.Geometry.EtaleSmooth
import Q484.Geometry.EtaleTower
import Q484.Geometry.EtaleAffine

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem dualLiftUnique.etale {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Over (Spec (.of K))} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
    (hf : dualLiftUnique f) : Etale f.left := by
  constructor
  intro U hU V hV e
  obtain ⟨a, b, tower, hu, hv⟩ := affineTower f hU hV e
  letI := (f.left.appLE U V e).hom.toAlgebra
  haveI := affineSmooth X hV hv
  haveI := affineSmooth Y hU hu
  change Algebra.Etale Γ(Y.left, U) Γ(X.left, V)
  apply etale_of_dual_points K
  exact hf.affine hV.fromSpec hU.fromSpec hv hu
    (IsScalarTower.toAlgHom K Γ(Y.left, U) Γ(X.left, V))
    (IsAffineOpen.SpecMap_appLE_fromSpec f.left hU hV e)

end Q484.Curve
