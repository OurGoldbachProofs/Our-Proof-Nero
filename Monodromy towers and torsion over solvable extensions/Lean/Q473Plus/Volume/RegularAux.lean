import Q473Plus.Volume.Avoidance

namespace Q473Plus.Volume.Cartier

/-- One global section is simultaneously regular on all affine pieces
of a finite cover, even for nonreduced boundary rings. -/
theorem regular_auxiliary_section {I A : Type} [Finite I]
    [AddCommGroup A] [Module ℂ A] {R : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsNoetherianRing (R i)]
    (value : ∀ i, A →ₗ[ℂ] R i)
    (generate : ∀ i (p : Ideal (R i)), p ∈ associatedPrimes (R i) (R i) →
      ∃ s, value i s ∉ p) :
    ∃ s, ∀ i, Function.Injective (fun z : R i => value i s * z) := by
  let P := fun i => ↥(associatedPrimes (R i) (R i))
  have : ∀ i, Finite (P i) := fun i =>
    (associatedPrimes.finite (R i) (R i)).to_subtype
  let eval : ∀ a : Σ i, P i, A →ₗ[ℂ] (R a.1 ⧸ a.2.val) := fun a =>
    (Ideal.Quotient.mkₐ ℂ a.2.val).toLinearMap.comp (value a.1)
  have h (a : Σ i, P i) : ∃ s, eval a s ≠ 0 := by
    obtain ⟨s, hs⟩ := generate a.1 a.2.val a.2.property
    exact ⟨s, fun hz => hs (Ideal.Quotient.eq_zero_iff_mem.mp hz)⟩
  obtain ⟨s, hs⟩ := avoid_associated_points eval h
  refine ⟨s, ?_⟩
  intro i
  have hr : IsSMulRegular (R i) (value i s) := by
    by_contra hn
    have hmem : value i s ∈ {r : R i | IsSMulRegular (R i) r}ᶜ := hn
    rw [← biUnion_associatedPrimes_eq_compl_regular (R i) (R i)] at hmem
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hp, hsp⟩ := Set.mem_iUnion.mp hp
    exact hs ⟨i, ⟨p, hp⟩⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hsp)
  exact hr

end Q473Plus.Volume.Cartier
