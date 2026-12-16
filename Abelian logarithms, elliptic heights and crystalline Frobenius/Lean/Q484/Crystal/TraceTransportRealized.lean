import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  {L M J : Type*} {D₀ : Ideal R}

def PrimitiveCover.realized (P : PrimitiveCover R B C T U V S L M J)
    (g : DividedPowers D₀) (N : ℕ) : Prop :=
  (∀ i x y, P.left.pull i (x • D R B y) = P.left.f i x • D R U (P.left.f i y)) ∧
  (∀ j x y, P.right.pull j (x • D R C y) = P.right.f j x • D R V (P.right.f j y)) ∧
  ∃ (K : Ideal S) (d : DividedPowers K) (pos : 0 < N) (hs : (N : S) = 0),
    K = D₀.map (algebraMap R S) ∧ g.IsDPMorphism d (algebraMap R S) ∧
    Nonempty (TraceChartSystem P.both K d pos hs)

end Q484.Crystal
