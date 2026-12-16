import Q484.Crystal.TraceTransportScalarHomology
import Q484.Crystal.TraceTransportScalarOverlap
import Q484.Crystal.TraceTransportScalarPull
import Q484.Crystal.TraceTransportScalarIntegral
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
  {D₀ : Ideal R} {D₁ : Ideal R'} {g : DividedPowers D₀} {d : DividedPowers D₁} {N N' : ℕ}

theorem trace_transport_realized_scalar
    (gg : g.IsDPMorphism d (algebraMap R R'))
    (hP : P.realized g N) (hQ : Q.realized d N')
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T]
    (a : L → L') (e : M → M')
    (left : ∀ t x, Q.left.f (a t) (algebraMap B B' x) = algebraMap U U' (P.left.f t x))
    (right : ∀ t y, Q.right.f (e t) (algebraMap C C' y) = algebraMap V V' (P.right.f t y))
    (w : (curveCech R B C T).homology) :
    Q.homologyMap k m (traceScalarHomology R R' B C T B' C' T' l r w) =
    traceScalarHomology R R' U V S U' V' S' l' r' (P.homologyMap i j w) := by
  rw [Q.homology_independent (a i) (e j) k m]
  obtain ⟨bl,br⟩ := trace_transport_scalar_overlap P Q i j (a i) (e j) l r l' r' b c
    (left i) (right j)
  refine trace_scalar_homology P Q i j (a i) (e j) l r l' r'
    (trace_transport_scalar_pull P.left Q.left a hP.1 hQ.1 left i)
    (trace_transport_scalar_pull P.right Q.right e hP.2.1 hQ.2.1 right j) bl ?_ w
  obtain ⟨I,h,pos,hs,ib,ph,⟨A⟩⟩ := hP.2.2
  obtain ⟨K,f,_,hz,_,pf,⟨D⟩⟩ := hQ.2.2
  let F := IsScalarTower.toAlgHom R S S'
  exact fun z => A.scalar_integral D W F (trace_scalar_pd g d gg ib ph pf F)
    (P.l i) (P.r j) (Q.l (a i)) (Q.r (e j)) (fun t => (bl t).symm) (fun t => (br t).symm) z

end Q484.Crystal

