import Q484.Crystal.TraceTransportScalarHomology
import Q484.Crystal.TraceTransportScalarOverlap
import Q484.Crystal.TraceTransportScalarPull

import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 3000000

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {B C T B' C' T' : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
  [Algebra B B'] [Algebra C C'] [Algebra T T']
  [IsScalarTower R B B'] [IsScalarTower R C C'] [IsScalarTower R T T']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  {U V S U' V' S' : Type u}
  [CommRing U] [CommRing V] [CommRing S] [CommRing U'] [CommRing V'] [CommRing S']
  [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R U'] [Algebra R V'] [Algebra R S']
  [Algebra R' U'] [Algebra R' V'] [Algebra R' S']
  [Algebra U U'] [Algebra V V'] [Algebra S S']
  [IsScalarTower R U U'] [IsScalarTower R V V'] [IsScalarTower R S S']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' S']
  [Algebra U S] [Algebra V S] [Algebra U' S'] [Algebra V' S']
  [IsScalarTower R U S] [IsScalarTower R V S]
  [IsScalarTower R' U' S'] [IsScalarTower R' V' S']
  {L M J L' M' J' : Type*}
  (P : PrimitiveCover R B C T U V S L M J)
  (Q : PrimitiveCover R' B' C' T' U' V' S' L' M' J')
  (i : L) (j : M) (k : L') (m : M')
  (l : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
  (r : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y))
  (l' : ∀ x, algebraMap S S' (algebraMap U S x) = algebraMap U' S' (algebraMap U U' x))
  (r' : ∀ y, algebraMap S S' (algebraMap V S y) = algebraMap V' S' (algebraMap V V' y))

include l r l' r' in
theorem trace_transport_small_integral_map
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T]
    (a : L → L') (e : M → M')
    (left : ∀ t x, Q.left.f (a t) (algebraMap B B' x) = algebraMap U U' (P.left.f t x))
    (right : ∀ t y, Q.right.f (e t) (algebraMap C C' y) = algebraMap V V' (P.right.f t y))
    (pu : ∀ t x y, P.left.pull t (x • D R B y) = P.left.f t x • D R U (P.left.f t y))
    (pv : ∀ t x y, P.right.pull t (x • D R C y) = P.right.f t x • D R V (P.right.f t y))
    (qu : ∀ t x y, Q.left.pull t (x • D R' B' y) = Q.left.f t x • D R' U' (Q.left.f t y))
    (qv : ∀ t x y, Q.right.pull t (x • D R' C' y) = Q.right.f t x • D R' V' (Q.right.f t y))
    (pi : ∀ x y : T, P.both.integral (P.l i) (P.r j) (x • D R T y) =
      P.both.f (P.l i) x * (P.both.f (P.r j) y - P.both.f (P.l i) y))
    (qi : (∀ z, Q.both.f (Q.l (a i)) (algebraMap T T' z) =
        algebraMap S S' (P.both.f (P.l i) z)) →
      (∀ z, Q.both.f (Q.r (e j)) (algebraMap T T' z) =
        algebraMap S S' (P.both.f (P.r j) z)) →
      ∀ x y : T', Q.both.integral (Q.l (a i)) (Q.r (e j)) (x • D R' T' y) =
        Q.both.f (Q.l (a i)) x * (Q.both.f (Q.r (e j)) y - Q.both.f (Q.l (a i)) y))
    (w : (curveCech R B C T).homology) :
    Q.homologyMap k m (traceScalarHomology R R' B C T B' C' T' l r w) =
    traceScalarHomology R R' U V S U' V' S' l' r' (P.homologyMap i j w) := by
  rw [Q.homology_independent (a i) (e j) k m]
  obtain ⟨bl,br⟩ := trace_transport_scalar_overlap P Q i j (a i) (e j) l r l' r' b c
    (left i) (right j)
  refine trace_scalar_homology P Q i j (a i) (e j) l r l' r'
    (trace_transport_scalar_pull P.left Q.left a pu qu left i)
    (trace_transport_scalar_pull P.right Q.right e pv qv right j) bl ?_ w
  intro z
  have hz : z ∈ Submodule.span T (Set.range (D R T)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ d : T, Q.both.integral (Q.l (a i)) (Q.r (e j))
      (KaehlerDifferential.map R R' T T' (d • z)) =
      algebraMap S S' (P.both.integral (P.l i) (P.r j) (d • z)) by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y,rfl⟩ := hv
    intro x
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul T' x,
      qi bl br, pi, bl, br, bl, map_mul, map_sub]
  | zero => simp
  | add x y _ _ hx hy => intro d; simp only [smul_add, map_add, hx, hy]
  | smul d x _ hx => intro t; rw [smul_smul, hx]

end Q484.Crystal
