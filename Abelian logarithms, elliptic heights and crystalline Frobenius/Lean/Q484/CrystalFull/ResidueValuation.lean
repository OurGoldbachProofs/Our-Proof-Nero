import Q484.CrystalFull.ResidueActions

namespace Q484.CrystalFull
open IsLocalRing
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

/-- For a prime residue field of the base there is no choice of its
embedding. Thus the given geometric markings need only be ring maps. -/
theorem align_valuation_automorphisms_profinite
    {K A : Type*} [Field K] [CommRing A] (B : ValuationSubring K)
    [Algebra A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (P : Ideal A) [P.IsMaximal] [(maximalIdeal B).LiesOver P]
    [Normal (A ⧸ P) (B ⧸ maximalIdeal B)]
    [Subsingleton ((A ⧸ P) →+* ResidueField B)]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    {ι k : Type*} [Field k] [Algebra (A ⧸ P) k]
    (u : ι → (k →+* ResidueField B)) (v : k →+* ResidueField B) :
    ∃ (g : ι → (K ≃+* K)) (σ : ι → (B ≃+* B))
      (ρ : ι → (ResidueField B ≃+* ResidueField B)), ∀ i,
      (ρ i).toRingHom.comp (u i) = v ∧
      (residue B).comp (σ i).toRingHom = (ρ i).toRingHom.comp (residue B) ∧
      B.toSubring.subtype.comp (σ i).toRingHom =
        (g i).toRingHom.comp B.toSubring.subtype := by
  let lift (f : k →+* ResidueField B) : k →ₐ[A ⧸ P] (B ⧸ maximalIdeal B) :=
    { (show k →+* (B ⧸ maximalIdeal B) from f) with
      commutes' := by
        intro x
        have h : f.comp (algebraMap (A ⧸ P) k) =
            (show (A ⧸ P) →+* ResidueField B from
              algebraMap (A ⧸ P) (B ⧸ maximalIdeal B)) := Subsingleton.elim _ _
        exact DFunLike.congr_fun h x }
  obtain ⟨τ,g,σ,ρ,h⟩ :=
    align_residue_automorphisms_profinite G P (maximalIdeal B) K (fun i => lift (u i)) (lift v)
  exact ⟨g,σ,ρ,fun i => (h i).2.2⟩

end Q484.CrystalFull
