import Q484.Signed.SelmerFiniteTransfer

namespace Q484.Signed

variable {R Y : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup Y] [Module R Y]
    {X : Fin 2 → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]

/-- One nonzero analytic component gives a finite strict quotient. On
the other side only a submodule of a cyclic quotient is needed. -/
theorem selmer_finite_signs {A : Type*} [Zero A] (L : Fin 2 → A)
    (k : ∀ i, X i →ₗ[R] Y)
    (nonzero : ∃ i, L i ≠ 0)
    (known : ∀ i, L i ≠ 0 → Module.Finite R (X i) ∧ Function.Surjective (k i))
    (other : ∀ i, L i = 0 → ∃ (I : Ideal R)
      (j : LinearMap.ker (k i) →ₗ[R] (R ⧸ I)), Function.Injective j) :
    ∀ i, Module.Finite R (X i) := by
  obtain ⟨i, hi⟩ := nonzero
  obtain ⟨hX, hs⟩ := known i hi
  letI : Module.Finite R (X i) := hX
  letI : Module.Finite R Y := Module.Finite.of_surjective (k i) hs
  intro j
  by_cases hj : L j = 0
  · obtain ⟨I, inc, hinj⟩ := other j hj
    letI : Module.Finite R (LinearMap.ker (k j)) := Module.Finite.of_injective inc hinj
    letI : Module.Finite R (LinearMap.range (k j)) :=
      Module.Finite.of_injective (LinearMap.range (k j)).subtype (Submodule.subtype_injective _)
    exact selmerFiniteOfKerRange (k j)
  · exact (known j hj).1

end Q484.Signed
