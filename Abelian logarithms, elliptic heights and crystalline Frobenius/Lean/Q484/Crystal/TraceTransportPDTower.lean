import Q484.Crystal.PDImplicit
import Q484.Crystal.TraceTransportDPSquare

namespace Q484.Crystal
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {I : Ideal R} {J : Ideal A} {K : Ideal B}

theorem trace_transport_pd_tower (g : DividedPowers I) (h : DividedPowers J)
    (k : DividedPowers K) (base : J = I.map (algebraMap R A))
    (ha : g.IsDPMorphism h (algebraMap R A)) (hb : g.IsDPMorphism k (algebraMap R B)) :
    h.IsDPMorphism k (algebraMap A B) := by
  apply DividedPowers.IsDPMorphism.of_comp g h k (algebraMap R A)
    (algebraMap A B) base ha
  rw [← IsScalarTower.algebraMap_eq R A B]
  exact hb

theorem trace_transport_pd_level (A : Type*) [CommRing A] [Algebra R A]
    {p a : ℕ} (hp : p.Prime) (ha : (p : R)^a = 0)
    {J : Ideal A} (h : DividedPowers J) :
    ((p^a : ℕ) : A) = 0 ∧ ∀ z ∈ J, IsNilpotent z := by
  have he : (p : A)^a = 0 := by
    simpa only [map_pow,map_natCast,map_zero] using congrArg (algebraMap R A) ha
  exact ⟨by rw [Nat.cast_pow,he],pdNilIdeal h hp he⟩

end Q484.Crystal
