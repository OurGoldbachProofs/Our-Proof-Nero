import Mathlib

namespace Q484.Rank

variable {G M ρ K : Type*} [AddCommGroup G] [AddCommGroup M] [Module ℚ M]
  [Field K] [CharZero K] (Γ : AddSubgroup G) (r : G →+ M)

/-- Passing to the rational span of a subgroup preserves the local log span. -/
theorem log_span_rationalization_eq (L : M →ₗ[ℚ] (ρ → K)) :
    Submodule.span K (L '' (Submodule.span ℚ (r '' (Γ : Set G)) : Set M)) =
      Submodule.span K ((L.toAddMonoidHom.comp r) '' (Γ : Set G)) := by
  apply le_antisymm
  · let S := Submodule.span K ((L.toAddMonoidHom.comp r) '' (Γ : Set G))
    have h : Submodule.span ℚ (r '' (Γ : Set G)) ≤
        (S.restrictScalars ℚ).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change L (r x) ∈ S
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact h hx
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨r x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩

/-- A rationally independent family generating up to nonzero integer multiples
determines the dimension of the rationalized subgroup. -/
theorem rationalization_finrank_eq {n : ℕ} (v : Fin n → Γ)
    (hind : LinearIndependent ℚ (fun i => r (v i : G)))
    (hgen : ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v)) :
    Module.finrank ℚ (Submodule.span ℚ (r '' (Γ : Set G))) = n := by
  let S := Submodule.span ℚ (Set.range (fun i => r (v i : G)))
  have h : Submodule.span ℤ (Set.range v) ≤
      (S.restrictScalars ℤ).comap (r.comp Γ.subtype).toIntLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change r (v i : G) ∈ S
    exact Submodule.subset_span (Set.mem_range_self i)
  have heq : Submodule.span ℚ (r '' (Γ : Set G)) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, hx'⟩ := hgen ⟨x, hx⟩
      have hh : (r.comp Γ.subtype) (a • (⟨x, hx⟩ : Γ)) ∈ S := h hx'
      rw [map_zsmul] at hh
      change a • r x ∈ S at hh
      have hm : (a : ℚ) • r x ∈ S := by
        rw [Int.cast_smul_eq_zsmul]
        exact hh
      have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      simpa [smul_smul, ha'] using S.smul_mem (a : ℚ)⁻¹ hm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨_, (v i).property, rfl⟩
  rw [heq]
  simpa [S] using finrank_span_eq_card hind

end Q484.Rank
