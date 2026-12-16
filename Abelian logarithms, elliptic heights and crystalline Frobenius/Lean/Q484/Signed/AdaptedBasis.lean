import Mathlib

namespace Q484.Signed

open Module Submodule Set

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

private theorem extend_inside_subspace (W : Submodule K E) {s : Set E}
    (hs : LinearIndepOn K id s) (h : s ⊆ W) :
    ∃ t : Set E, s ⊆ t ∧ LinearIndepOn K id t ∧ span K t = W := by
  refine ⟨hs.extend h, hs.subset_extend h, hs.linearIndepOn_extend h,
    le_antisymm (Submodule.span_le.mpr (hs.extend_subset h)) ?_⟩
  exact SetLike.coe_subset_coe.mp (by simpa using hs.subset_span_extend h)

/- Section 8.2. Extend a basis of the intersection inside each subspace.
   The extra vectors on the second side span a space disjoint from U. -/
theorem simultaneous_adapted_basis [FiniteDimensional K E] (U V : Submodule K E) :
    ∃ (b : Basis (Fin (finrank K E)) K E) (s t : Set (Fin (finrank K E))),
      span K (b '' s) = U ∧ span K (b '' t) = V := by
  classical
  obtain ⟨s, _, hs, he⟩ := extend_inside_subspace (U ⊓ V)
    (linearIndepOn_empty K id) (empty_subset _)
  have hs' : s ⊆ (↑(U ⊓ V : Submodule K E) : Set E) := by
    rw [← he]
    exact subset_span
  obtain ⟨u, hsu, hu, eu⟩ := extend_inside_subspace U hs (fun _ h => (hs' h).1)
  obtain ⟨v, hsv, hv, ev⟩ := extend_inside_subspace V hs (fun _ h => (hs' h).2)
  have hd : Disjoint (span K s) (span K (v \ s)) := by
    apply disjoint_span_of_linearIndepOn_id_union disjoint_sdiff_right
    exact hv.mono (union_subset hsv sdiff_subset)
  rw [he] at hd
  have hl : span K (v \ s) ≤ V := (span_mono sdiff_subset).trans_eq ev
  have hd' : Disjoint (span K u) (span K (v \ s)) := by
    rw [eu]
    exact disjoint_iff.mpr (le_bot_iff.mp <| le_trans
      (show U ⊓ span K (v \ s) ≤ (U ⊓ V) ⊓ span K (v \ s) from
        le_inf (le_inf inf_le_left (inf_le_right.trans hl)) inf_le_right)
      hd.le_bot)
  have hi := hu.id_union (hv.mono sdiff_subset) hd'
  let b := Basis.extend hi
  letI := Fintype.ofFinite (hi.extend (subset_univ _))
  let c := b.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm)
  have hr : u ∪ (v \ s) ⊆ range c := by
    rw [show range c = range b from b.range_reindex _, Basis.range_extend]
    exact hi.subset_extend _
  have hru : u ⊆ range c := subset_union_left.trans hr
  have hrv : v ⊆ range c := by
    intro x hx
    by_cases h : x ∈ s
    · exact hru (hsu h)
    · exact hr (Or.inr ⟨hx, h⟩)
  refine ⟨c, c ⁻¹' u, c ⁻¹' v, ?_, ?_⟩
  · rwa [image_preimage_eq_of_subset hru]
  · rwa [image_preimage_eq_of_subset hrv]

end Q484.Signed
