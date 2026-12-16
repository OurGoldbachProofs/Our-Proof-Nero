import Q473Plus.Volume.Stalk
import Q473Plus.Volume.Normalization

open AlgebraicGeometry TopologicalSpace

namespace Q473Plus.Volume

theorem irreducible_boundary_quotient {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (x : A)
    (hker : RingHom.ker f = Ideal.span ({x} : Set A))
    (J : Ideal A) (hJ : IsLeast {P : Ideal A | P.IsPrime ∧ x ∈ P} J) :
    IrreducibleSpace (PrimeSpectrum B) := by
  have : J.IsPrime := hJ.1.1
  have hle : RingHom.ker f ≤ J := by
    rw [hker]
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr hJ.1.2
  have hp : (J.map f).IsPrime := Ideal.map_isPrime_of_surjective hf hle
  have hx : f x = 0 := by
    change x ∈ RingHom.ker f
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton x)
  have he : nilradical B = J.map f := by
    refine le_antisymm (nilradical_le_prime _) ?_
    rw [nilradical_eq_sInf]
    apply le_sInf
    intro P hP
    have hprime : P.IsPrime := hP
    apply Ideal.map_le_iff_le_comap.mpr
    apply hJ.2
    refine ⟨hprime.comap f, ?_⟩
    change f x ∈ P
    rw [hx]
    exact P.zero_mem
  apply PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
  rw [he]
  exact hp

/-- The ideal of the marked thickening is read in the ambient local
ring before quotienting. Its least prime may be obtained after a
faithfully flat extension, including a strict henselization. -/
theorem clopen_from_local_equations (X : Scheme) [NoetherianSpace X]
    {A B : X → Type*} [∀ x, CommRing (A x)] [∀ x, CommRing (B x)]
    [∀ x, Algebra (A x) (B x)] [∀ x, Module.FaithfullyFlat (A x) (B x)]
    (f : ∀ x, A x →+* X.presheaf.stalk x) (hf : ∀ x, Function.Surjective (f x))
    (t : ∀ x, A x) (hker : ∀ x, RingHom.ker (f x) = Ideal.span ({t x} : Set (A x)))
    (branch : ∀ x, ∃ J : Ideal (B x), IsLeast
      {P : Ideal (B x) | P.IsPrime ∧ algebraMap (A x) (B x) (t x) ∈ P} J)
    (marked : Set (irreducibleComponents X)) : IsClopen (⋃ Z ∈ marked, Z.val) := by
  refine clopen_of_irreducible_stalks X ?_ marked
  intro x
  obtain ⟨J, hJ⟩ := branch x
  exact irreducible_boundary_quotient (f x) (hf x) (t x) (hker x) _
    (descend_coordinate_prime (t x) J hJ)

end Q473Plus.Volume
