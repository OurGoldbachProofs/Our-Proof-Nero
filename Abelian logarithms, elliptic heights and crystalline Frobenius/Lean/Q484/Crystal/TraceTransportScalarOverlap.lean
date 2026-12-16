import Q484.Crystal.TraceTransportScalarSquare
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
private theorem trace_scalar_endpoint {A D E : Type u} [CommRing A] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R D] [Algebra R E] [Algebra A D] [IsScalarTower R A D]
    (b : A) [IsLocalization.Away b D] (f g : D →ₐ[R] E)
    (h : ∀ x, f (algebraMap A D x) = g (algebraMap A D x)) : ∀ x, f x = g x := by
  have e : f = g := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    apply AlgHom.ext
    exact h
  exact DFunLike.congr_fun e

include l r l' r' in
theorem trace_transport_scalar_overlap (b : B) (c : C)
    [IsLocalization.Away b T] [IsLocalization.Away c T]
    (left : ∀ x, Q.left.f k (algebraMap B B' x) = algebraMap U U' (P.left.f i x))
    (right : ∀ y, Q.right.f m (algebraMap C C' y) = algebraMap V V' (P.right.f j y)) :
    (∀ z, Q.both.f (Q.l k) (algebraMap T T' z) = algebraMap S S' (P.both.f (P.l i) z)) ∧
    (∀ z, Q.both.f (Q.r m) (algebraMap T T' z) = algebraMap S S' (P.both.f (P.r j) z)) := by
  have lift (p : J) (q : J') (A : Type u) [CommRing A] [Algebra R A] [Algebra A T]
      [IsScalarTower R A T] (a : A) [IsLocalization.Away a T]
      (e : ∀ x, Q.both.f q (algebraMap T T' (algebraMap A T x)) =
        algebraMap S S' (P.both.f p (algebraMap A T x))) :
      ∀ z, Q.both.f q (algebraMap T T' z) = algebraMap S S' (P.both.f p z) :=
    trace_scalar_endpoint a (((Q.both.f q).restrictScalars R).comp (IsScalarTower.toAlgHom R T T'))
      ((IsScalarTower.toAlgHom R S S').comp (P.both.f p)) e
  constructor
  · apply lift (P.l i) (Q.l k) B b
    intro x
    rw [l,Q.lf,P.lf,left,l']
  · apply lift (P.r j) (Q.r m) C c
    intro y
    rw [r,Q.rf,P.rf,right,r']

end Q484.Crystal
