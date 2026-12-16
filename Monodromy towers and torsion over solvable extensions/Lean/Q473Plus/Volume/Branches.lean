import Q473Plus.Volume.Kummer

open TopologicalSpace

namespace Q473Plus.Volume

/-- A root chart may only be available after passing to a faithfully
flat local extension. Contract its least prime through that extension. -/
theorem descend_coordinate_prime {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] (x : A) (J : Ideal B)
    (h : IsLeast {Q : Ideal B | Q.IsPrime ∧ algebraMap A B x ∈ Q} J) :
    IsLeast {P : Ideal A | P.IsPrime ∧ x ∈ P} (J.under A) := by
  refine ⟨⟨h.1.1.comap (algebraMap A B), h.1.2⟩, ?_⟩
  intro P hp
  have : P.IsPrime := hp.1
  obtain ⟨Q, hq, hover⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B) P
  have eq : P = Q.under A := hover.over
  have hx : x ∈ Q.under A := eq ▸ hp.2
  have hle := h.2 (show Q.IsPrime ∧ algebraMap A B x ∈ Q from ⟨hq, hx⟩)
  rw [eq]
  intro z hz
  exact hle (show algebraMap A B z ∈ J from hz)

/-- A neighbourhood with irreducible support forces every global
component through the point to have the same closure. -/
theorem component_eq_of_irreducible_neighbourhood {X : Type*} [TopologicalSpace X]
    {x : X} {U : Set X} (ho : IsOpen U) (hu : IsIrreducible U) (hx : x ∈ U)
    (Z : irreducibleComponents X) (hz : x ∈ Z.val) : Z.val = closure U := by
  have sub : Z.val ⊆ closure U :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen Z.property.1.2 ho
      ⟨x, hz, hx⟩).trans (closure_mono Set.inter_subset_right)
  exact Set.Subset.antisymm sub (Z.property.2 hu.closure sub)

theorem marked_components_clopen {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (marked : Set (irreducibleComponents X)) :
    IsClopen (⋃ Z ∈ marked, Z.val) := by
  letI : Finite (irreducibleComponents X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  refine marked_support_clopen (fun Z : irreducibleComponents X => Z.val)
    (fun Z => isClosed_of_mem_irreducibleComponents _ Z.property) ?_ ?_ marked
  · intro x
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩
  · intro x Y Z hy hz
    obtain ⟨U, ho, hu, hx⟩ := chart x
    exact Subtype.ext ((component_eq_of_irreducible_neighbourhood ho hu hx Y hy).trans
      (component_eq_of_irreducible_neighbourhood ho hu hx Z hz).symm)

end Q473Plus.Volume
