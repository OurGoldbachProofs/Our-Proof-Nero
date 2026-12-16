import Q484.Crystal.TraceTransportScalarSpec

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {A : WeierstrassCurve.Affine R}

set_option maxHeartbeats 2000000 in
instance traceCurveScalarSubsingleton : Subsingleton (TraceCurveScalar A S) where
  allEq f g := by
    have hu : f.affine = g.affine :=
      trace_transport_u_ext A _ _ (f.x.trans g.x.symm) (f.y.trans g.y.symm)
    have hv : f.infinity = g.infinity :=
      trace_infinity_ext A _ _ (f.t.trans g.t.symm) (f.z.trans g.z.symm)
    have ht : f.both = g.both := by
      apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY A))
      apply AlgHom.ext
      intro x
      change f.both (algebraMap A.CoordinateRing (pdAffineIntersection A) x) =
        g.both (algebraMap A.CoordinateRing (pdAffineIntersection A) x)
      rw [f.left,g.left,hu]
    cases f
    cases g
    cases hu
    cases hv
    cases ht
    rfl

end Q484.Crystal

