import Q484.Crystal.TraceTransportRealizedScalar

namespace Q484.Crystal
universe u
set_option maxHeartbeats 5000000

section
variable {R : Type u} (R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
  {B C T B' C' T' : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R' B' T'] [IsScalarTower R' C' T']

noncomputable def traceScalarHomologyOfMaps
    (fU : B →ₐ[R] B') (fV : C →ₐ[R] C') (fT : T →ₐ[R] T')
    (fu : ∀ x, fT (algebraMap B T x) = algebraMap B' T' (fU x))
    (fv : ∀ x, fT (algebraMap C T x) = algebraMap C' T' (fV x)) :
    (curveCech R B C T).homology →ₛₗ[algebraMap R R'] (curveCech R' B' C' T').homology := by
  letI : Algebra B B' := fU.toRingHom.toAlgebra
  letI : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r =>
    (fU.commutes r).symm
  letI : Algebra C C' := fV.toRingHom.toAlgebra
  letI : IsScalarTower R C C' := IsScalarTower.of_algebraMap_eq fun r =>
    (fV.commutes r).symm
  letI : Algebra T T' := fT.toRingHom.toAlgebra
  letI : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun r =>
    (fT.commutes r).symm
  exact traceScalarHomology R R' B C T B' C' T' fu fv

end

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
  {D₀ : Ideal R} {D₁ : Ideal R'} {g : DividedPowers D₀} {d : DividedPowers D₁} {N N' : ℕ}

theorem trace_transport_realized_maps
    (P : PrimitiveCover R B C T U V S L M J)
    (Q : PrimitiveCover R' B' C' T' U' V' S' L' M' J')
    (i : L) (j : M) (k : L') (m : M')
    (gg : g.IsDPMorphism d (algebraMap R R'))
    (hP : P.realized g N) (hQ : Q.realized d N')
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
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
  exact trace_transport_realized_scalar P Q i j k m hu hv fu fv gg hP hQ W b c kU kV
    (fun a x => (DFunLike.congr_fun (ku a) x).symm)
    (fun a x => (DFunLike.congr_fun (kv a) x).symm) w

end Q484.Crystal
