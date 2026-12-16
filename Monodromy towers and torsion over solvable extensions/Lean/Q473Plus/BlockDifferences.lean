import Q473Plus.WordAction

namespace Q473Plus
open Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]

noncomputable def blockLie (X : Matrix (Fin n) (Fin n) ℤ_[p])
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]) :=
  (X.mulVec z.1,-X.transpose.mulVec z.2)

theorem block_differences
    (A : G → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (h : ℕ) (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (S : Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]))
    (upper : ∀ g ∈ Subgroup.derivedSeries G h, ∀ x ∈ L,
      ∃ X ∈ S, ∃ z ∈ L, A g x - x - blockLie X z ∈ matrixImages S L)
    (closed : IsClosed (actionDifferences A h L : Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))))
    (lower : ∀ X ∈ S, ∀ z ∈ L, blockLie X z ∈ closure {v | ∃ g ∈ Subgroup.derivedSeries G h,
      ∃ x ∈ L, A g x - x = v}) :
    actionDifferences A h L = matrixImages S L := by
  apply le_antisymm
  · rw [actionDifferences,AddSubgroup.closure_le]
    rintro _ ⟨g,hg,x,hx,rfl⟩
    obtain ⟨X,hX,z,hz,err⟩ := upper g hg x hx
    have mem : blockLie X z ∈ matrixImages S L :=
      AddSubgroup.subset_closure ⟨X,hX,z,hz,rfl⟩
    change A g x - x ∈ matrixImages S L
    simpa only [sub_add_cancel] using (matrixImages S L).add_mem err mem
  · rw [matrixImages,AddSubgroup.closure_le]
    rintro _ ⟨X,hX,z,hz,rfl⟩
    have sub : {v | ∃ g ∈ Subgroup.derivedSeries G h, ∃ x ∈ L, A g x - x = v} ⊆
        (actionDifferences A h L : Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) := AddSubgroup.subset_closure
    exact closure_minimal sub closed (lower X hX z hz)

end Q473Plus

