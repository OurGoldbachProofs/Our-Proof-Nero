import Q484.CrystalFull.LiftChart
import Q484.Crystal.TraceSchemeLocal
import Q484.Crystal.TraceGlobalWitness
import Q484.Crystal.TraceSpecialOpen
import Q484.Crystal.TraceSchemePoints
import Q484.Crystal.TraceRingGen
import Q484.Crystal.TraceChartWitness
import Q484.Crystal.TraceCanonicalChart

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
universe u

/- The same integral scheme endomorphism supplies the graph on both
fibres. Neither a chosen affine neighbourhood nor its equations are input. -/
set_option maxHeartbeats 1800000 in
theorem graph_of_scheme_endomorphism {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : E = W.map B.toSubring.subtype) (hd : D = W.map (residue B))
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (ns : ∀ n : ℤ, b ≠ (n : AddMonoid.End D.toAffine.Point))
    {X : Scheme.{u}} (j : Spec (.of W.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of ↥B)) (o : Spec (.of ↥B) ⟶ X)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B W.CoordinateRing)))
    (m : X ⟶ X) (hm : m ≫ p = p)
    (gen : ∀ P, (traceCanonicalChart B.toSubring.subtype W j E he o outside).point P ≫ m =
      (traceCanonicalChart B.toSubring.subtype W j E he o outside).point (a P))
    (spec : ∀ P, (traceCanonicalChart (residue B) W j D hd o outside).point P ≫ m =
      (traceCanonicalChart (residue B) W j D hd o outside).point (b P)) :
    ∃ T : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents D (MvPolynomial.map (residue B) ∘ T) b := by
  let cg := traceCanonicalChart B.toSubring.subtype W j E he o outside
  let cs := traceCanonicalChart (residue B) W j D hd o outside
  obtain ⟨v,w,hv,comm⟩ := trace_global_witness W W j j D hd hd cs cs m b ns spec
  obtain ⟨d,hd',π,square,hπ⟩ := traceSchemeLocal j j m _ _ comm p (by rw [hm,hj]) hj
  obtain ⟨point,hpoint⟩ := trace_away_point ↥B W.CoordinateRing (ResidueField B)
    (residue B) v hv d hd'
  obtain ⟨H,heq⟩ := trace_ring_gen W d
  obtain ⟨t,ht,htd⟩ := trace_chart_witness (residue B) W d (Localization.Away d)
    D hd H heq point hpoint
  have g := trace_scheme_points_of_global _ W W j j E E he he cg cg m a gen π hπ square.symm
  have s := trace_scheme_points_of_global _ W W j j D D hd hd cs cs m b spec π hπ square.symm
  have g' := trace_morphism_points_of_scheme _ W W π hπ E E he he a g
  have s' := trace_morphism_points_of_scheme _ W W π hπ D D hd hd b s
  exact graph_of_model_chart B W d (Localization.Away d)
    (algebraMap W.CoordinateRing (Localization.Away d) ∘ traceRingCoords W)
    (traceSchemePull π hπ ∘ traceRingCoords W) rfl rfl E D he hd a b H heq t ht htd
    (trace_action_of_morphism _ _ _ _ _ _ _ _ _ g')
    (trace_action_of_morphism _ _ _ _ _ _ _ _ _ s')

end Q484.CrystalFull

