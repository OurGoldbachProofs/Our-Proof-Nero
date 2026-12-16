import Mathlib

namespace Q484.Mixed

theorem finite_join_exists {K L T : Type*} [Field K] [Field L] [Algebra K L]
    [Finite T] (E : T → IntermediateField K L) [∀ i, FiniteDimensional K (E i)] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ ∀ i, E i ≤ F := by
  classical
  letI := Fintype.ofFinite T
  have aux (s : Finset T) :
      ∃ F : IntermediateField K L, FiniteDimensional K F ∧ ∀ i ∈ s, E i ≤ F := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⊥, (IntermediateField.botEquiv K L).symm.toLinearEquiv.finiteDimensional,
        by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F, hF, hs⟩ := ih
      refine ⟨E i ⊔ F, IntermediateField.finiteDimensional_sup _ _, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact le_sup_left
      · exact (hs k h).trans le_sup_right
  obtain ⟨F, hF, hs⟩ := aux Finset.univ
  exact ⟨F, hF, fun i => hs i (Finset.mem_univ i)⟩

end Q484.Mixed
