import Q484.Crystal.TraceTransportComparison
import Q484.Crystal.TraceTransportCurveScalar
import Q484.Crystal.TraceTransportCurveScalarUnique
import Q484.Crystal.TraceTransportActions

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {A B W : WeierstrassCurve.Affine R}
  {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
  {N M p r q : ℕ}
set_option maxHeartbeats 3500000

noncomputable def traceCurveExtension (A : WeierstrassCurve.Affine R) (S : Type u)
    [CommRing S] [Algebra R S] : TraceCurveScalar A S :=
  Classical.choice (by
    obtain ⟨f,v,t,fx,fy,vt,vz,l,s⟩ := trace_transport_scalar_rings A S
    exact ⟨⟨f,v,t,fx,fy,vt,vz,l,s⟩⟩)

theorem TraceFrobAction.naturality [W.IsElliptic]
    (gg : g.IsDPMorphism d (algebraMap R S))
    (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction d M (A.map (algebraMap R S)) (W.map (algebraMap R S)) q)
    (w : (curveCech R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology) :
    Q.cover.homologyMap Q.start Q.stop ((traceCurveExtension W S).map w) =
      (traceCurveExtension A S).map (P.cover.homologyMap P.start P.stop w) := by
  obtain ⟨f,h,e⟩ := TraceFrobAction.scalar gg P Q
  rw [Subsingleton.elim (traceCurveExtension W S) h,Subsingleton.elim (traceCurveExtension A S) f]
  exact e w

theorem TraceFrobAction.unique [A.IsElliptic] [W.IsElliptic]
    (P Q : TraceFrobAction g N A W (p^r)) (I : TraceFrobAction g N W W 1) :
    P.cover.homologyMap P.start P.stop = Q.cover.homologyMap Q.start Q.stop := by
  have e := TraceFrobAction.comp (p := p) (r := r) (s := 0) I Q P
  exact e.trans ((congrArg (Q.cover.homologyMap Q.start Q.stop).comp
    (TraceFrobAction.id I)).trans (LinearMap.comp_id _))

theorem TraceFrobAction.padic [W.IsElliptic]
    [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] R S]
    (P : TraceFrobAction (traceTransportPadicPD p R) N A W q)
    (Q : TraceFrobAction (traceTransportPadicPD p S) M
       (A.map (algebraMap R S)) (W.map (algebraMap R S)) q)
    (w : (curveCech R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology) :
    Q.cover.homologyMap Q.start Q.stop ((traceCurveExtension W S).map w) =
      (traceCurveExtension A S).map (P.cover.homologyMap P.start P.stop w) :=
  TraceFrobAction.naturality (trace_transport_padic_scalar p R S) P Q w

end Q484.Crystal


