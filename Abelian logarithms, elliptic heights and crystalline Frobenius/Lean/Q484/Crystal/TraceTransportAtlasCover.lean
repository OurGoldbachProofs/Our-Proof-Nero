import Q484.Crystal.TraceTransportAtlasRestriction
import Q484.Crystal.TraceTransportAtlasRing

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B T U S : Type u} [CommRing R] [CommRing B] [CommRing T] [CommRing U]
  [CommRing S] [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [IsScalarTower R B T] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*} {N : ℕ}

structure TraceChartSystem (E : PrimitiveSystem R B U L) (I : Ideal U)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : U) = 0) where
  atlas : TracePathAtlas R U B I N L
  ef : E.f = atlas.f
  ei : E.integral = atlas.integral h pos hN
  pair : ∀ i x y, E.pull i (x • D R B y) = atlas.f i x • D R U (atlas.f i y)

variable {E : PrimitiveSystem R B U L} {F : PrimitiveSystem R T S J}
  {I : Ideal U} {K : Ideal S} {h : DividedPowers I} {k : DividedPowers K}
  {pos : 0 < N} {hN : (N : U) = 0} {hN' : (N : S) = 0}

structure TraceChartSquare (P : TraceChartSystem E I h pos hN)
    (Q : TraceChartSystem F K k pos hN') (l : L → J) where
  pd : h.IsDPMorphism k (algebraMap U S)
  shift : L → AdjoinRoot (X^N : S[X]) →ₐ[S] AdjoinRoot (X^N : S[X])
  params : ∀ i j, Q.atlas.ev (l i) (l j) (shift i (AdjoinRoot.root _)) =
    algebraMap U S (P.atlas.ev i j (AdjoinRoot.root _))
  square : ∀ i, (Q.atlas.path (l i)).comp (IsScalarTower.toAlgHom R B T) =
    ((shift i).restrictScalars R).comp
      ((traceTruncBase N (IsScalarTower.toAlgHom R U S)).comp (P.atlas.path i))

namespace TraceChartSquare
variable {P : TraceChartSystem E I h pos hN} {Q : TraceChartSystem F K k pos hN'}
    {l : L → J} (H : TraceChartSquare P Q l)

include H in
theorem integral (i j : L) (w : Ω[B⁄R]) :
    F.integral (l i) (l j) (KaehlerDifferential.map R R B T w) =
      algebraMap U S (E.integral i j w) := by
  rw [Q.ei,P.ei]
  exact P.atlas.restrict_integral Q.atlas h k pos hN hN' H.pd l H.shift H.params H.square i j w

include H in
theorem ring_square (i : L) (x : B) :
    F.f (l i) (algebraMap B T x) = algebraMap U S (E.f i x) := by
  rw [P.ef,Q.ef]
  exact P.atlas.restrict_ring Q.atlas l H.shift H.params H.square i x

include H in
theorem pull_square (i : L) (w : Ω[B⁄R]) :
    F.pull (l i) (KaehlerDifferential.map R R B T w) =
      KaehlerDifferential.map R R U S (E.pull i w) := by
  refine kahler_add_ext ((F.pull (l i)).comp
    ((KaehlerDifferential.map R R B T).restrictScalars R))
    (((KaehlerDifferential.map R R U S).restrictScalars R).comp (E.pull i)) ?_ w
  intro x y
  change F.pull (l i) (KaehlerDifferential.map R R B T (x • D R B y)) =
    KaehlerDifferential.map R R U S (E.pull i (x • D R B y))
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul T x,
    Q.pair, P.pair, map_smul, KaehlerDifferential.map_D,
    ← Q.ef,← P.ef,H.ring_square,H.ring_square,algebraMap_smul]

end TraceChartSquare

variable {C V : Type u} [CommRing C] [CommRing V] [Algebra R C] [Algebra R V]
  [Algebra C T] [IsScalarTower R C T] [Algebra V S] [IsScalarTower R V S]
  {M : Type*} {G : PrimitiveSystem R C V M} {I' : Ideal V} {k' : DividedPowers I'}
  {hV : (N : V) = 0}

def PrimitiveCover.ofTraceCharts
    {P : TraceChartSystem E I h pos hN} {Q : TraceChartSystem F K k pos hN'}
    {T' : TraceChartSystem G I' k' pos hV} {l : L → J} {r : M → J}
    (left : TraceChartSquare P Q l) (right : TraceChartSquare T' Q r) :
    PrimitiveCover R B C T U V S L M J where
  left := E
  right := G
  both := F
  l := l
  r := r
  lf := left.ring_square
  rf := right.ring_square
  lp := left.pull_square
  rp := right.pull_square
  li := left.integral
  ri := right.integral

end Q484.Crystal
