import Q484.Crystal.KahlerSmall

namespace Q484.Crystal.SmallSystem
open KaehlerDifferential
universe u
variable {R B T U S : Type u} [CommRing R] [CommRing B] [CommRing T]
  [CommRing U] [CommRing S] [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [IsScalarTower R B T] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*} {f : L → B →ₐ[R] U} {g : J → T →ₐ[R] S}
  (P : SmallSystem f) (F : SmallSystem g) (l : L → J)
  (lf : ∀ i x, g (l i) (algebraMap B T x) = algebraMap U S (f i x))

include lf in
theorem pull_square (i : L) (w : Ω[B⁄R]) :
    F.pull (l i) (KaehlerDifferential.map R R B T w) =
      KaehlerDifferential.map R R U S (P.pull i w) := by
  refine kahler_add_ext ((F.pull (l i)).comp
    ((KaehlerDifferential.map R R B T).restrictScalars R))
    (((KaehlerDifferential.map R R U S).restrictScalars R).comp (P.pull i)) ?_ w
  intro x y
  change F.pull (l i) (KaehlerDifferential.map R R B T (x • D R B y)) =
    KaehlerDifferential.map R R U S (P.pull i (x • D R B y))
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul T x,
    F.pull_pair,P.pull_pair,map_smul,KaehlerDifferential.map_D,lf,lf,algebraMap_smul]

include lf in
theorem integral_square (i k : L) (w : Ω[B⁄R]) :
    F.integral (l i) (l k) (KaehlerDifferential.map R R B T w) =
      algebraMap U S (P.integral i k w) := by
  refine kahler_add_ext ((F.integral (l i) (l k)).comp
    ((KaehlerDifferential.map R R B T).restrictScalars R))
    ((IsScalarTower.toAlgHom R U S).toLinearMap.comp (P.integral i k)) ?_ w
  intro x y
  change F.integral (l i) (l k) (KaehlerDifferential.map R R B T (x • D R B y)) =
    algebraMap U S (P.integral i k (x • D R B y))
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul T x,
    F.integral_pair,P.integral_pair,map_mul,map_sub,lf,lf,lf]

variable {C V : Type u} [CommRing C] [CommRing V] [Algebra R C] [Algebra R V]
  [Algebra C T] [IsScalarTower R C T] [Algebra V S] [IsScalarTower R V S]
  {M : Type*} {q : M → C →ₐ[R] V}

def cover (P : SmallSystem f) (Q : SmallSystem q) (F : SmallSystem g)
    (l : L → J) (r : M → J)
    (lf : ∀ i x, g (l i) (algebraMap B T x) = algebraMap U S (f i x))
    (rf : ∀ j y, g (r j) (algebraMap C T y) = algebraMap V S (q j y)) :
    PrimitiveCover R B C T U V S L M J where
  left := P.toPrimitiveSystem
  right := Q.toPrimitiveSystem
  both := F.toPrimitiveSystem
  l := l
  r := r
  lf i x := by rw [F.agrees,P.agrees,lf]
  rf j y := by rw [F.agrees,Q.agrees,rf]
  lp := P.pull_square F l lf
  rp := Q.pull_square F r rf
  li := P.integral_square F l lf
  ri := Q.integral_square F r rf

end Q484.Crystal.SmallSystem
