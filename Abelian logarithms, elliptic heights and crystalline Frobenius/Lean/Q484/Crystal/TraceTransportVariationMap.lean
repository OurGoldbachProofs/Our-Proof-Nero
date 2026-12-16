import Q484.Crystal.TraceTransportMatrixScalarEq
import Q484.Crystal.TraceTransportDualEval

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
  {I : Ideal R} {J : Ideal S} {g : DividedPowers I} {h : DividedPowers J}
  {f : R →+* S} {v : R →+* DualNumber R} {w : S →+* DualNumber S}
  {A : WeierstrassCurve.Affine R} {B : WeierstrassCurve.Affine S}
  [A.IsElliptic] [B.IsElliptic] {N M : ℕ}

theorem TraceFrobAction.variation_map (gg : g.IsDPMorphism h f)
    (comm : (traceDualMap f).comp v = w.comp f) (e : A.map f = B)
    (P : TraceFrobAction (splitPD g R) N (A.map (algebraMap R (DualNumber R))) (A.map v) 1)
    (Q : TraceFrobAction (splitPD h S) M (B.map (algebraMap S (DualNumber S))) (B.map w) 1) :
    (P.matrix.map TrivSqZeroExt.snd).map f = Q.matrix.map TrivSqZeroExt.snd := by
  subst B
  have base : (traceDualMap f).comp (algebraMap R (DualNumber R)) =
      (algebraMap S (DualNumber S)).comp f := RingHom.ext (trace_dual_map_inl f)
  have eq := TraceFrobAction.matrix_map_eq (trace_dual_map_pd gg) P Q
    (congrArg (fun a : R →+* DualNumber S => A.map a) base)
    (congrArg (fun a : R →+* DualNumber S => A.map a) comm)
  rw [← eq]
  rfl

end Q484.Crystal
