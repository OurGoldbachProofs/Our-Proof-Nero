import Q484.Crystal.TraceChartBaseChange

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve.Affine
universe u
set_option maxHeartbeats 2800000

theorem trace_special_square {B L : Type u} [CommRing B] [Field L] [DecidableEq L]
    (i : B →+* L) (Z N : WeierstrassCurve.Affine B)
    {X Y U V : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (k : Spec (.of N.CoordinateRing) ⟶ Y) [IsOpenImmersion k]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i) (hv : E = N.map i)
    (o : Spec (.of B) ⟶ X) (o' : Spec (.of B) ⟶ Y)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range k))
    (m : X ⟶ Y) (π : U ⟶ X) (π' : V ⟶ Y)
    (j₀ : Spec (.of (Z.map i).CoordinateRing) ⟶ U) [IsOpenImmersion j₀]
    (k₀ : Spec (.of (N.map i).CoordinateRing) ⟶ V) [IsOpenImmersion k₀]
    (s : Spec (.of L) ⟶ U) (s' : Spec (.of L) ⟶ V)
    (hs : Disjoint (Set.range s) (Set.range j₀))
    (hs' : Disjoint (Set.range s') (Set.range k₀))
    (hz : s ≫ π = Spec.map (CommRingCat.ofHom i) ≫ o)
    (hz' : s' ≫ π' = Spec.map (CommRingCat.ofHom i) ≫ o')
    (ha : j₀ ≫ π = Spec.map (CommRingCat.ofHom (CoordinateRing.map Z i)) ≫ j)
    (ha' : k₀ ≫ π' = Spec.map (CommRingCat.ofHom (CoordinateRing.map N i)) ≫ k)
    (u : U ⟶ V) (sq : π ≫ m = u ≫ π')
    (β : AddMonoid.End E.toAffine.Point)
    (act : ∀ P, (traceCanonicalChart (RingHom.id L) (Z.map i) j₀ E he s hs).point P ≫ u =
      (traceCanonicalChart (RingHom.id L) (N.map i) k₀ E hv s' hs').point (β P)) :
    ∀ P, (traceCanonicalChart i Z j E he o ho).point P ≫ m =
      (traceCanonicalChart i N k E hv o' ho').point (β P) := by
  intro P
  rw [← trace_chart_base_change i Z j E he o ho j₀ s hs π hz ha P,
    Category.assoc,sq,← Category.assoc,act,
    trace_chart_base_change i N k E hv o' ho' k₀ s' hs' π' hz' ha']

end Q484.Crystal

