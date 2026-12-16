import Mathlib

namespace Q484.Signed

/-- The nonzero locus on a compact layer cannot meet every deeper layer
without meeting the intersection. -/
theorem kummerLayerVanish {D L : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]
    [Zero L] [TopologicalSpace L] [DiscreteTopology L]
    (tower : ℕ → Subgroup D) (hd : Antitone tower)
    (hc : ∀ i, IsClosed (tower i : Set D)) (n : ℕ) (c : tower n → L)
    (hcont : Continuous c) (hz : ∀ g : tower n, (g : D) ∈ (⨅ i, tower i) → c g = 0) :
    ∃ m, ∃ h : n ≤ m, ∀ g : tower m, c ⟨g.val,hd h g.property⟩ = 0 := by
  letI : CompactSpace ↥(tower n) := isCompact_iff_compactSpace.mp (hc n).isCompact
  let t : ℕ → Set ↥(tower n) := fun i => {g | (g : D) ∈ tower i ∧ c g ≠ 0}
  have hcl (i : ℕ) : IsClosed (t i) :=
    ((hc i).preimage continuous_subtype_val).inter
      ((isClosed_discrete ({z : L | z ≠ 0})).preimage hcont)
  have hstep (i : ℕ) : t (i+1) ⊆ t i :=
    fun _ hg => ⟨hd (Nat.le_succ i) hg.1, hg.2⟩
  by_contra h
  have hne (i : ℕ) : (t i).Nonempty := by
    by_contra hempty
    refine h ⟨max n i, le_max_left _ _, fun g => ?_⟩
    by_contra hne
    exact hempty ⟨⟨g.val,hd (le_max_left n i) g.property⟩,
      hd (le_max_right n i) g.property, hne⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hstep hne (hcl 0).isCompact hcl
  have hall := Set.mem_iInter.mp hg
  exact (hall n).2 (hz g (Subgroup.mem_iInf.mpr fun i => (hall i).1))

end Q484.Signed
