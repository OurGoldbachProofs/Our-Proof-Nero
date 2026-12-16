import Mathlib

namespace Q484.Local

open PrimeSpectrum
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def chartPrime (ev : R →ₐ[K] K) : PrimeSpectrum R :=
  ⟨RingHom.ker ev.toRingHom, RingHom.ker_isPrime ev.toRingHom⟩

theorem separateDenseSections [IsReduced R] (S : Set (R →ₐ[K] K))
    (hd : closure (chartPrime '' S) = Set.univ) {f g : R}
    (h : ∀ ev ∈ S, ev f = ev g) : f = g := by
  have inc : chartPrime '' S ⊆ zeroLocus {f - g} := by
    rintro _ ⟨ev, hev, rfl⟩
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    change ev (f - g) = 0
    rw [map_sub, h ev hev, sub_self]
  have hz := closure_minimal inc (isClosed_zeroLocus _)
  rw [hd, Set.univ_subset_iff, zeroLocus_eq_univ_iff, Set.singleton_subset_iff] at hz
  exact sub_eq_zero.mp (IsReduced.eq_zero _ (show IsNilpotent (f - g) from hz))

/-- The closed points suffice over an algebraically closed ground field.
The Jacobson radical of zero is the nilradical, also for reducible charts. -/
theorem separateSections [IsReduced R] [IsAlgClosed K] [Algebra.FiniteType K R]
    {f g : R} (h : ∀ ev : R →ₐ[K] K, ev f = ev g) : f = g := by
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have hn : f - g ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    letI : m.IsMaximal := hm
    letI : Field (R ⧸ m) := Ideal.Quotient.field m
    letI : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
    let φ : (R ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply φ.injective
    rw [map_zero]
    change (φ.comp (Ideal.Quotient.mkₐ K m)) (f - g) = 0
    rw [map_sub, h _, sub_self]
  exact sub_eq_zero.mp (IsReduced.eq_zero _ (show IsNilpotent (f - g) from hn))

theorem chartPrime_dense [IsReduced R] [IsAlgClosed K] [Algebra.FiniteType K R] :
    DenseRange (chartPrime (K := K) (R := R)) := by
  rw [denseRange_iff_closure_range, ← zeroLocus_vanishingIdeal_eq_closure,
    zeroLocus_eq_univ_iff]
  intro f hf
  have hz : f = 0 := by
    apply separateSections (K := K)
    intro ev
    rw [map_zero]
    exact (mem_vanishingIdeal _ _).mp hf (chartPrime ev) ⟨ev, rfl⟩
  rw [hz]
  exact Ideal.zero_mem _

end Q484.Local
