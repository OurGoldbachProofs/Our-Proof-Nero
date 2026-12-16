import Q484.Curve.GeometricEndDifferential
import Q484.Geometry.BasisLog

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sigmaBasisCoordinateMatrix {F : Type} [Field F] {d : ℕ} (A : AbelianVariety F)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (hc : ∀ v i, Lie.eval A.variety A.origin v (C.germ i) = basis.repr v i)
    (f : A.variety ⟶ A.variety) [IsMonHom f] :
    A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (C.pull f (MonObj.one_comp (X := fieldSource F) f)) =
      LinearMap.toMatrix basis basis (factorDifferential A A f) := by
    ext i j
    let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C good) j
    have hv : v = basis j := by
      apply (lieParameterEquiv A C good).injective
      change (fun i => Lie.eval A.variety A.origin v (C.germ i)) =
        (fun i => Lie.eval A.variety A.origin (basis j) (C.germ i))
      rw [show (fun i => Lie.eval A.variety A.origin v (C.germ i)) = Pi.single j 1 from
        A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C good) j]
      funext l
      rw [hc]
      simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
    rw [LinearMap.toMatrix_apply]
    exact (factorGermEval A A f C v i).symm.trans
      ((hc _ i).trans (by rw [hv]))

end Q484.Curve
