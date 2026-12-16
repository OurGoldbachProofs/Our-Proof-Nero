import Q484.Crystal.DefectFormula

namespace Q484.Crystal

variable (F : Type) {K α : Type} [Field F] [Field K] [Algebra F K] [DecidableEq α]
    (p : α → Set K) (h : periodBounds F p)

include h

theorem period_defect_iff_drop (t : Finset α) :
    periodDefect (periodRank F p) t = 1 ↔
      Algebra.trdeg F (periodField F p t) < ((3 * t.card : ℕ) : Cardinal) := by
  rw [← periodRank_cast F p h t, Nat.cast_lt]
  have hb := periodRank_bounds F p h t
  unfold periodDefect
  omega

theorem period_unique_minimal_drop
    (hex : ∃ t, Algebra.trdeg F (periodField F p t) < ((3 * t.card : ℕ) : Cardinal)) :
    ∃! s : Finset α, s.Nonempty ∧ ∀ t : Finset α,
      Algebra.trdeg F (periodField F p t) < ((3 * t.card : ℕ) : Cardinal) ↔ s ⊆ t := by
  obtain ⟨t, ht⟩ := hex
  obtain ⟨s,⟨hs,he⟩,_⟩ := defect_principal (periodRank F p) (periodRank_bounds F p h)
    (periodRank_submodular F p h) ⟨t, (period_defect_iff_drop F p h t).mpr ht⟩
  have hn : s.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [periodDefect] at hs
  refine ⟨s,⟨hn,fun u => (period_defect_iff_drop F p h u).symm.trans (he u)⟩,?_⟩
  intro u hu
  apply Finset.Subset.antisymm
  · exact (hu.2 s).mp ((period_defect_iff_drop F p h s).mp hs)
  · exact (he u).mp ((period_defect_iff_drop F p h u).mpr
      ((hu.2 u).mpr (Finset.Subset.refl u)))

end Q484.Crystal
