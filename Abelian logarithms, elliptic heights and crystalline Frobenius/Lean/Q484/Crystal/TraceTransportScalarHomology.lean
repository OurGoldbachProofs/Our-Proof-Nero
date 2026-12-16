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
  (pl : ∀ x, Q.left.pull k (KaehlerDifferential.map R R' B B' x) =
    KaehlerDifferential.map R R' U U' (P.left.pull i x))
  (pr : ∀ y, Q.right.pull m (KaehlerDifferential.map R R' C C' y) =
    KaehlerDifferential.map R R' V V' (P.right.pull j y))
  (pf : ∀ z, Q.both.f (Q.l k) (algebraMap T T' z) = algebraMap S S' (P.both.f (P.l i) z))
  (pi : ∀ w, Q.both.integral (Q.l k) (Q.r m) (KaehlerDifferential.map R R' T T' w) =
    algebraMap S S' (P.both.integral (P.l i) (P.r j) w))

include r pl pr pf pi in
theorem trace_scalar_one_map (w : (Ω[B⁄R] × Ω[C⁄R]) × T) :
    Q.oneMap k m (traceScalarOne R R' B C T B' C' T' w) =
      traceScalarOne R R' U V S U' V' S' (P.oneMap i j w) := by
  apply Prod.ext
  · exact Prod.ext (pl w.1.1) (pr w.1.2)
  · change Q.both.f (Q.l k) (algebraMap T T' w.2) -
        Q.both.integral (Q.l k) (Q.r m)
          (KaehlerDifferential.map R' R' C' T' (KaehlerDifferential.map R R' C C' w.1.2)) =
      algebraMap S S' (P.both.f (P.l i) w.2 -
        P.both.integral (P.l i) (P.r j) (KaehlerDifferential.map R R C T w.1.2))
    rw [← trace_scalar_square R R' C T C' T' r, pf, pi, map_sub]

include pl pr pf pi in
theorem trace_scalar_classes_map (w : LinearMap.ker (kahlerTotalNext R B C T) ⧸
    cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) :
    Q.classes k m (traceScalarClasses R R' B C T B' C' T' l r w) =
    traceScalarClasses R R' U V S U' V' S' l' r' (P.classes i j w) := by
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R' U' V' S') _
      (kahlerTotalSquare R' U' V' S'))
      (Q.cycles k m (traceScalarCycles R R' B C T B' C' T' l r z)) =
      Submodule.Quotient.mk (traceScalarCycles R R' U V S U' V' S' l' r' (P.cycles i j z))
    apply congrArg
    apply Subtype.ext
    exact trace_scalar_one_map P Q i j k m r pl pr pf pi z.val

include pl pr pf pi in
theorem trace_scalar_homology (w : (curveCech R B C T).homology) :
    Q.homologyMap k m (traceScalarHomology R R' B C T B' C' T' l r w) =
    traceScalarHomology R R' U V S U' V' S' l' r' (P.homologyMap i j w) := by
  simp only [PrimitiveCover.homologyMap, traceScalarHomology, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [trace_scalar_classes_map P Q i j k m l r l' r' pl pr pf pi]

end Q484.Crystal
