import Q484.Compression.CollapsedRank

namespace Q484.Compression

private theorem collapsedFull_exists {P U : Type*} [Fintype U]
    (j : ↥(collapsedFull P U)) : ∃ u : U, j.val = Sum.inr u := by
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp j.property
  exact ⟨u, hu.symm⟩

noncomputable def collapsedEquiv (P U : Type*) [Fintype U] :
    ↥(collapsedFull P U) ≃ U where
  toFun j := Classical.choose (collapsedFull_exists j)
  invFun u := ⟨Sum.inr u, Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  left_inv j := Subtype.ext (Classical.choose_spec (collapsedFull_exists j)).symm
  right_inv u := by
    let j : ↥(collapsedFull P U) :=
      ⟨Sum.inr u, Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
    exact Sum.inr_injective (Classical.choose_spec (collapsedFull_exists j)).symm

theorem collapsedEquiv_val {P U : Type*} [Fintype U] (j : ↥(collapsedFull P U)) :
    j.val = Sum.inr (collapsedEquiv P U j) :=
  Classical.choose_spec (collapsedFull_exists j)

@[simp] theorem collapsedEquiv_symm_val (P : Type*) {U : Type*} [Fintype U] (u : U) :
    ((collapsedEquiv P U).symm u).val = Sum.inr u := rfl

end Q484.Compression
