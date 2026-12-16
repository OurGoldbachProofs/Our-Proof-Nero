import Q484.Crystal.TraceTransportRealizedMaps
import Q484.Crystal.TraceTransportSmallIntegralMap

namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 6000000
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {B C T B' C' T' : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  {U V S U' V' S' : Type u}
  [CommRing U] [CommRing V] [CommRing S] [CommRing U'] [CommRing V'] [CommRing S']
  [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R U'] [Algebra R V'] [Algebra R S']
  [Algebra R' U'] [Algebra R' V'] [Algebra R' S']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' S']
  [Algebra U S] [Algebra V S] [Algebra U' S'] [Algebra V' S']
  [IsScalarTower R U S] [IsScalarTower R V S]
  [IsScalarTower R' U' S'] [IsScalarTower R' V' S']
  {L M J L' M' J' : Type*}

theorem trace_transport_small_maps
    (P : PrimitiveCover R B C T U V S L M J)
    (Q : PrimitiveCover R' B' C' T' U' V' S' L' M' J')
    (i : L) (j : M) (k : L') (m : M')
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T]
    (fU : U →ₐ[R] U') (fV : V →ₐ[R] V') (fT : S →ₐ[R] S')
    (hU : B →ₐ[R] B') (hV : C →ₐ[R] C') (hT : T →ₐ[R] T')
    (kU : L → L') (kV : M → M')
    (fu : ∀ x, fT (algebraMap U S x) = algebraMap U' S' (fU x))
    (fv : ∀ x, fT (algebraMap V S x) = algebraMap V' S' (fV x))
    (hu : ∀ x, hT (algebraMap B T x) = algebraMap B' T' (hU x))
    (hv : ∀ x, hT (algebraMap C T x) = algebraMap C' T' (hV x))
    (ku : ∀ a, fU.comp (P.left.f a) = ((Q.left.f (kU a)).restrictScalars R).comp hU)
    (kv : ∀ a, fV.comp (P.right.f a) = ((Q.right.f (kV a)).restrictScalars R).comp hV)
    (pu : ∀ i x y, P.left.pull i (x • D R B y) = P.left.f i x • D R U (P.left.f i y))
    (pv : ∀ i x y, P.right.pull i (x • D R C y) = P.right.f i x • D R V (P.right.f i y))
    (qu : ∀ i x y, Q.left.pull i (x • D R' B' y) = Q.left.f i x • D R' U' (Q.left.f i y))
    (qv : ∀ i x y, Q.right.pull i (x • D R' C' y) = Q.right.f i x • D R' V' (Q.right.f i y))
    (pi : ∀ x y, P.both.integral (P.l i) (P.r j) (x • D R T y) =
      P.both.f (P.l i) x * (P.both.f (P.r j) y - P.both.f (P.l i) y))
    (qi : (∀ z, Q.both.f (Q.l (kU i)) (hT z) = fT (P.both.f (P.l i) z)) →
      (∀ z, Q.both.f (Q.r (kV j)) (hT z) = fT (P.both.f (P.r j) z)) →
      ∀ x y, Q.both.integral (Q.l (kU i)) (Q.r (kV j)) (x • D R' T' y) =
        Q.both.f (Q.l (kU i)) x * (Q.both.f (Q.r (kV j)) y - Q.both.f (Q.l (kU i)) y))
    (w : (curveCech R B C T).homology) :
    Q.homologyMap k m (traceScalarHomologyOfMaps R' hU hV hT hu hv w) =
      traceScalarHomologyOfMaps R' fU fV fT fu fv (P.homologyMap i j w) := by
  letI : Algebra B B' := hU.toRingHom.toAlgebra
  letI : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r =>
    (hU.commutes r).symm
  letI : Algebra C C' := hV.toRingHom.toAlgebra
  letI : IsScalarTower R C C' := IsScalarTower.of_algebraMap_eq fun r =>
    (hV.commutes r).symm
  letI : Algebra T T' := hT.toRingHom.toAlgebra
  letI : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun r =>
    (hT.commutes r).symm
  letI : Algebra U U' := fU.toRingHom.toAlgebra
  letI : IsScalarTower R U U' := IsScalarTower.of_algebraMap_eq fun r =>
    (fU.commutes r).symm
  letI : Algebra V V' := fV.toRingHom.toAlgebra
  letI : IsScalarTower R V V' := IsScalarTower.of_algebraMap_eq fun r =>
    (fV.commutes r).symm
  letI : Algebra S S' := fT.toRingHom.toAlgebra
  letI : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq fun r =>
    (fT.commutes r).symm
  exact trace_transport_small_integral_map P Q i j k m hu hv fu fv b c kU kV
    (fun a x => (DFunLike.congr_fun (ku a) x).symm)
    (fun a x => (DFunLike.congr_fun (kv a) x).symm) pu pv qu qv pi qi w

end Q484.Crystal
