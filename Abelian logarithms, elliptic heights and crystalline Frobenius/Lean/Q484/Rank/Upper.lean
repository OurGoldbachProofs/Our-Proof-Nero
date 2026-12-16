import Mathlib

namespace Q484.Rank

variable {M ρ K : Type*} [AddCommGroup M] [Module ℚ M]
  [Field K] [CharZero K]
  (U : Submodule ℚ M) [FiniteDimensional ℚ U] (L : M →ₗ[ℚ] (ρ → K))

-- Section 11. Pass from the rational subgroup space to a finite list of logs.
theorem log_span_finBasis_eq :
    Submodule.span K (Set.range (fun i => L ((Module.finBasis ℚ U i : U) : M))) =
      Submodule.span K (L '' (U : Set M)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ U i).property, rfl⟩
  · let S := Submodule.span K (Set.range (fun i => L ((Module.finBasis ℚ U i : U) : M)))
    have h : (⊤ : Submodule ℚ U) ≤
        (S.restrictScalars ℚ).comap (L.comp U.subtype) := by
      rw [← (Module.finBasis ℚ U).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change L ((Module.finBasis ℚ U i : U) : M) ∈ S
      exact Submodule.subset_span (Set.mem_range_self i)
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact h (show (⟨x, hx⟩ : U) ∈ (⊤ : Submodule ℚ U) from Submodule.mem_top)

theorem log_span_finrank_le [Fintype ρ] :
    Module.finrank K (Submodule.span K (L '' (U : Set M))) ≤
      min (Module.finrank ℚ U) (Fintype.card ρ) := by
  apply le_min
  · rw [← log_span_finBasis_eq U L]
    let v := fun i => L ((Module.finBasis ℚ U i : U) : M)
    rw [← Fintype.range_linearCombination K v]
    simpa using (LinearMap.finrank_range_le (Fintype.linearCombination K v))
  · simpa using (Submodule.finrank_le (Submodule.span K (L '' (U : Set M))))

end Q484.Rank

