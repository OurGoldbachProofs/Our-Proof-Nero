import Q484.Crystal.TraceChartRingBase

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial
universe u
set_option maxHeartbeats 2000000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)

theorem trace_chart_base_change_aux {X X' : Scheme.{u}}
    (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i)
    (o : Spec (.of B) ⟶ X) (ho : Disjoint (Set.range o) (Set.range j))
    (j' : Spec (.of (Z.map i).CoordinateRing) ⟶ X') [IsOpenImmersion j']
    (o' : Spec (.of L) ⟶ X') (ho' : Disjoint (Set.range o') (Set.range j'))
    (π : X' ⟶ X)
    (hz : o' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ o)
    (ha : j' ≫ π = Spec.map (CommRingCat.ofHom (CoordinateRing.map Z i)) ≫ j)
    (he' : E = (Z.map i).map (RingHom.id L)) (P : E.toAffine.Point) :
    (traceCanonicalChart (RingHom.id L) (Z.map i) j' E he' o' ho').point P ≫ π =
      (traceCanonicalChart i Z j E he o ho).point P := by
  by_cases hp : P = 0
  · rw [hp,trace_canonical_zero (RingHom.id L) (Z.map i) j' E he' o' ho',
      trace_canonical_zero i Z j E he o ho]
    change (Spec.map (𝟙 (CommRingCat.of L)) ≫ o') ≫ π = _
    rw [Spec.map_id,Category.id_comp,hz]
  obtain ⟨g,hg,rfl⟩ := trace_ring_point_surj (RingHom.id L) (Z.map i) E he' P hp
  obtain ⟨hf,eq⟩ := trace_chart_ring_base_change i Z E he he' g hg
  have left := (traceCanonicalChart (RingHom.id L) (Z.map i) j' E he' o' ho').affine g hg
  have right := (traceCanonicalChart i Z j E he o ho).affine (g.comp (CoordinateRing.map Z i)) hf
  rw [left,eq,right,Category.assoc,ha]
  change _ = Spec.map (CommRingCat.ofHom (CoordinateRing.map Z i) ≫ CommRingCat.ofHom g) ≫ j
  rw [Spec.map_comp,Category.assoc]

end Q484.Crystal
