import Q473Plus.Volume.BranchCenter

namespace Q473Plus.Volume.Cartier

variable {A : Type} [CommRing A] {I P J : Ideal A}

theorem branch_exists [P.IsPrime] (h : I ≤ P) :
    ∃ k : I.minimalPrimes, k.val ≤ P := by
  obtain ⟨k, hk, hle⟩ := Ideal.exists_minimalPrimes_le h
  exact ⟨⟨k, hk⟩, hle⟩

/-- Only primes through the given centre enter the least-prime test. -/
theorem branch_eq_least
    (least : IsLeast {Q : Ideal A | Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P} J)
    (k : I.minimalPrimes) (hk : k.val ≤ P) : k.val = J := by
  have h : J ≤ k.val := least.2 ⟨k.property.1.1, k.property.1.2, hk⟩
  exact le_antisymm (k.property.2 ⟨least.1.1, least.1.2.1⟩ h) h

theorem branch_unique
    (least : IsLeast {Q : Ideal A | Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P} J)
    (k : I.minimalPrimes) (hk : k.val ≤ P) :
    ∀ l : I.minimalPrimes, l.val ≤ P → l = k := by
  intro l hl
  exact Subtype.ext ((branch_eq_least least l hl).trans (branch_eq_least least k hk).symm)

theorem branch_existsUnique [P.IsPrime] (h : I ≤ P)
    (least : IsLeast {Q : Ideal A | Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P} J) :
    ∃! k : I.minimalPrimes, k.val ≤ P := by
  obtain ⟨k, hk⟩ := branch_exists h
  exact ⟨k, hk, branch_unique least k hk⟩

theorem branch_principal_least [P.IsPrime] {x : A} (hx : x ∈ P)
    (least : IsLeast {Q : Ideal A | Q.IsPrime ∧ x ∈ Q} J) :
    IsLeast {Q : Ideal A | Q.IsPrime ∧ Ideal.span {x} ≤ Q ∧ Q ≤ P} J := by
  refine ⟨⟨least.1.1, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr least.1.2),
    least.2 ⟨inferInstance, hx⟩⟩, ?_⟩
  intro Q hQ
  exact least.2 ⟨hQ.1, hQ.2.1 (Ideal.subset_span (Set.mem_singleton x))⟩

open scoped Classical

theorem branch_ideal_equation {R S ι : Type} [CommRing R] [CommRing S]
    {ray : Ray} {ε : ℚ} {m : ℕ}
    (C : ToricPatch ray m ε S) (D : BranchData ray ε ι)
    (f : R →+* S) (y : R) (p : Prop)
    (least : IsLeast {Q : Ideal A | Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P} J)
    (period : I.minimalPrimes → ℕ) (k : I.minimalPrimes) (hk : k.val ≤ P)
    (sheet : (Fin D.rank → ℤ) ⧸ D.L)
    (hperiod : period k = Function.minimalPeriod
      (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) sheet)
    (inside : p ↔ P ∈ ⋃ l ∈ {l | MarkedIndex D.s ((ε * ray.length : ℚ) : ℝ)
      (period l)}, {Q : Ideal A | l.val ≤ Q})
    (base : Associated (f y) C.extracted) :
    Associated (f (cutEquation p y)) (if D.selected then C.extracted else 1) :=
  branch_center_equation C D f y p P (fun l : I.minimalPrimes => {Q | l.val ≤ Q})
    period k hk (branch_unique least k hk) sheet hperiod inside base

end Q473Plus.Volume.Cartier
