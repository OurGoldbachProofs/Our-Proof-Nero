import Q473Plus.Volume.Branches

open AlgebraicGeometry TopologicalSpace

namespace Q473Plus.Volume

/-- The generic point of every component through x is a generalization
of x, hence is in the image of the spectrum of the stalk. -/
theorem component_eq_stalk_closure (X : Scheme) (x : X)
    [IrreducibleSpace (Spec (X.presheaf.stalk x))]
    (Z : irreducibleComponents X) (hz : x ∈ Z.val) :
    Z.val = closure (Set.range (X.fromSpecStalk x)) := by
  have hclosed := isClosed_of_mem_irreducibleComponents Z.val Z.property
  have hgen : closure ({Z.property.1.genericPoint} : Set X) = Z.val :=
    Z.property.1.isGenericPoint_genericPoint hclosed
  have hmem : Z.property.1.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr (hgen.symm ▸ hz)
  have hsub : Z.val ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    conv_lhs => rw [← hgen]
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  have hirr : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (Spec (X.presheaf.stalk x))).image
        (X.fromSpecStalk x) (X.fromSpecStalk x).continuous.continuousOn
  exact Set.Subset.antisymm hsub (Z.property.2 hirr.closure hsub)

/-- This applies to the scheme-theoretic pullback, with no reduction
and no requirement of a Zariski-local Kummer presentation. -/
theorem clopen_of_irreducible_stalks (X : Scheme) [NoetherianSpace X]
    (loc : ∀ x : X, IrreducibleSpace (Spec (X.presheaf.stalk x)))
    (marked : Set (irreducibleComponents X)) : IsClopen (⋃ Z ∈ marked, Z.val) := by
  have : Finite (irreducibleComponents X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  refine marked_support_clopen (fun Z : irreducibleComponents X => Z.val)
    (fun Z => isClosed_of_mem_irreducibleComponents _ Z.property) ?_ ?_ marked
  · intro x
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩
  · intro x Y Z hy hz
    have := loc x
    exact Subtype.ext ((component_eq_stalk_closure X x Y hy).trans
      (component_eq_stalk_closure X x Z hz).symm)

end Q473Plus.Volume
