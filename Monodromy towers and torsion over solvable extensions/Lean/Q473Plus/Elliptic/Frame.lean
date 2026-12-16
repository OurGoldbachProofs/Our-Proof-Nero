import Q473Plus.Elliptic.Double

noncomputable section
namespace Q473Plus.Elliptic
open Module
variable {p : ℕ} [Fact p.Prime]

theorem tripleFrame (L : Submodule ℤ_[p] (Triple ℚ_[p])) (fg : L.FG)
    (full : Submodule.span ℚ_[p] (L : Set (Triple ℚ_[p])) = ⊤) :
    ∃ x y z, L = lattice ℤ_[p] x y z := by
  classical
  letI : Submodule.IsLattice ℚ_[p] L := Submodule.IsLattice.of_fg ℚ_[p] fg
  letI : Submodule.IsFullLattice ℚ_[p] L := { span_eq_top := full }
  letI := Submodule.IsLattice.free ℚ_[p] L
  letI := Submodule.IsLattice.finite ℚ_[p] L
  let a := finBasis ℤ_[p] L
  have dim : finrank ℤ_[p] L = 3 := by
    have h := finrank_eq_card_basis (a.extendOfIsFullLattice ℚ_[p])
    rw [Fintype.card_fin] at h
    rw [← h]
    simp [Triple, Module.finrank_prod]
  let b := a.reindex (finCongr dim)
  let v : Fin 3 → Triple ℚ_[p] := L.subtype ∘ b
  have eq : Set.range v = ({v 0,v 1,v 2} : Set _) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  refine ⟨v 0,v 1,v 2,?_⟩
  rw [lattice,← eq]
  change L = Submodule.span ℤ_[p] (Set.range (L.subtype ∘ b))
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem fullNonzero (L : Submodule ℤ_[p] (Triple ℚ_[p]))
    (full : Submodule.span ℚ_[p] (L : Set (Triple ℚ_[p])) = ⊤) : L ≠ ⊥ := by
  intro h
  rw [h] at full
  simp at full

end Q473Plus.Elliptic
