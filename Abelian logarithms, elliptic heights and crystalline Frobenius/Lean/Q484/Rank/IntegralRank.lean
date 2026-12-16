import Mathlib

namespace Q484.Rank

/-- The integral rank is unchanged upon adjoining elements whose nonzero
multiples belong to the span. The subgroup may have torsion. -/
theorem integral_finrank_eq {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [Module ℚ M] (Γ : AddSubgroup G) (r : G →+ M) {n : ℕ} (v : Fin n → Γ)
    (hind : LinearIndependent ℚ (fun i => r (v i : G)))
    (hgen : ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v)) :
    n = Module.finrank ℤ Γ := by
  have hv : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh := congrArg (r.comp Γ.subtype) hc
    rw [map_sum, map_zero] at hh
    simp only [map_zsmul] at hh
    have hq : ∑ j, (c j : ℚ) • r (v j : G) = 0 := by
      simp only [Int.cast_smul_eq_zsmul]
      exact hh
    have hi := Fintype.linearIndependent_iff.mp hind (fun j => (c j : ℚ)) hq i
    exact_mod_cast hi
  have he : Module.rank ℤ (Submodule.span ℤ (Set.range v)) = Module.rank ℤ Γ := by
    apply le_antisymm (Submodule.rank_le _)
    by_contra! h
    obtain ⟨x, hx⟩ := Submodule.exists_smul_notMem_of_rank_lt h
    obtain ⟨a, ha, hax⟩ := hgen x
    exact hx a ha hax
  unfold Module.finrank
  rw [← he]
  change n = Module.finrank ℤ (Submodule.span ℤ (Set.range v))
  simpa using (finrank_span_eq_card hv).symm

end Q484.Rank
