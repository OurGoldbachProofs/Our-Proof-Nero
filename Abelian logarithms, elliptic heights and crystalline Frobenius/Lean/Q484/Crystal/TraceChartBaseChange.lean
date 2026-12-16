import Q484.Crystal.TraceChartBaseAux

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial
universe u
set_option maxHeartbeats 2000000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)

theorem trace_chart_base_change {X X' : Scheme.{u}}
    (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i)
    (o : Spec (.of B) ⟶ X) (ho : Disjoint (Set.range o) (Set.range j))
    (j' : Spec (.of (Z.map i).CoordinateRing) ⟶ X') [IsOpenImmersion j']
    (o' : Spec (.of L) ⟶ X') (ho' : Disjoint (Set.range o') (Set.range j'))
    (π : X' ⟶ X)
    (hz : o' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ o)
    (ha : j' ≫ π = Spec.map (CommRingCat.ofHom (CoordinateRing.map Z i)) ≫ j)
    (P : E.toAffine.Point) :
    (traceCanonicalChart (RingHom.id L) (Z.map i) j' E he o' ho').point P ≫ π =
      (traceCanonicalChart i Z j E he o ho).point P :=
  trace_chart_base_change_aux i Z j E he o ho j' o' ho' π hz ha he P

end Q484.Crystal

