import Q473Plus.Elliptic.Transfer

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Module
variable {p : ℕ} [Fact p.Prime]

theorem three (L : Submodule ℤ_[p] (Triple ℤ_[p])) :
    ∃ x y z, L.map tracePart = lattice ℤ_[p] x y z := by
  classical
  let b := finBasis ℤ_[p] L
  have rank : finrank ℤ_[p] L ≤ 3 := by
    apply (Submodule.finrank_le L).trans
    simp [Triple,Module.finrank_prod]
  let v := fun j : Fin 3 =>
    if h : j.val < finrank ℤ_[p] L then tracePart (b ⟨j.val,h⟩).val else 0
  have eq : L.map tracePart = Submodule.span ℤ_[p] (Set.range v) := by
    apply le_antisymm
    · have he : L = Submodule.span ℤ_[p] (Set.range (L.subtype ∘ b)) := by
        rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
          Submodule.range_subtype]
      conv_lhs => rw [he]
      rw [Submodule.map_span,← Set.range_comp]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i.val,lt_of_lt_of_le i.isLt rank⟩,by simp [v,i.isLt]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      unfold v
      split
      · exact ⟨_,(b _).property,rfl⟩
      · exact Submodule.zero_mem _
  refine ⟨v 0,v 1,v 2,?_⟩
  rw [eq,lattice]
  apply congrArg (Submodule.span ℤ_[p])
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end Q473Plus.Elliptic.Theta
