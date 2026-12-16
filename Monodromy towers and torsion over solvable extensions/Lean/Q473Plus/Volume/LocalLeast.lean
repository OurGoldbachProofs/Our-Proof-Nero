import Q473Plus.Volume.Branches
import Q473Plus.Volume.BranchIdeal

namespace Q473Plus.Volume.Cartier

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (P : Ideal R) [P.IsPrime] [IsLocalization P.primeCompl A]

theorem contract_local_least (y : R) (J : Ideal A)
    (h : IsLeast {Q : Ideal A | Q.IsPrime ∧ algebraMap R A y ∈ Q} J) :
    IsLeast {Q : Ideal R | Q.IsPrime ∧ Ideal.span {y} ≤ Q ∧ Q ≤ P} (J.under R) := by
  have hd := ((IsLocalization.isPrime_iff_isPrime_disjoint P.primeCompl A J).mp h.1.1).2
  refine ⟨⟨h.1.1.comap (algebraMap R A), Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr h.1.2), ?_⟩, ?_⟩
  · intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hd (show x ∈ P.primeCompl from hn) hx
  · intro Q hQ
    have dis : Disjoint (P.primeCompl : Set R) (Q : Set R) :=
      Set.disjoint_left.mpr fun _ hx hmem => hx (hQ.2.2 hmem)
    have prime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl A Q hQ.1 dis
    have eq := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl A hQ.1 dis
    have hy : y ∈ (Q.map (algebraMap R A)).under R := by
      rw [eq]
      exact hQ.2.1 (Ideal.subset_span (Set.mem_singleton y))
    have le := h.2 (show (Q.map (algebraMap R A)).IsPrime ∧
      algebraMap R A y ∈ Q.map (algebraMap R A) from ⟨prime, hy⟩)
    rw [← eq]
    intro x hx
    exact le (show algebraMap R A x ∈ J from hx)

theorem least_of_kummer_at_prime {B C : Type} [CommRing B] [CommRing C]
    [Algebra A B] [Module.FaithfullyFlat A B] [Algebra B C]
    [Algebra.IsIntegral B C] [IsDomain C] (inj : Function.Injective (algebraMap B C))
    (y : R) (t : C) (n : ℕ) (hn : 0 < n)
    (heq : algebraMap B C (algebraMap A B (algebraMap R A y)) = t ^ n)
    (ht : (Ideal.span ({t} : Set C)).IsPrime) :
    ∃ J, IsLeast {Q : Ideal R | Q.IsPrime ∧ Ideal.span {y} ≤ Q ∧ Q ≤ P} J := by
  have h := kummer_coordinate_prime inj _ t n hn heq ht
  have h' := descend_coordinate_prime (algebraMap R A y) _ h
  exact ⟨_, contract_local_least P y _ h'⟩

end Q473Plus.Volume.Cartier
