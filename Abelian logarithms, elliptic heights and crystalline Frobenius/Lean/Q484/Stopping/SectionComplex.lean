import Q484.Stopping.SectionRank
import Q484.Stopping.Complexify

namespace Q484.Stopping
open Module

theorem section_dimension_complex {κ : Type} [Fintype κ]
    (F : Set (κ → ℤ)) (φ : (κ → ℚ) →ₗ[ℚ] ℚ) (Φ : (κ → ℂ) →ₗ[ℂ] ℂ)
    (hc : ∀ x : κ → ℚ, φ x = 0 → Φ (fun i => (x i : ℂ)) = 0)
    (h : ∃ x ∈ equationSpace ℂ F, Φ x ≠ 0) :
    finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker φ : Submodule ℚ (κ → ℚ)) <
      finrank ℚ (equationSpace ℚ F) := by
  apply section_dimension
  by_contra! hall
  have hk : equationSpace ℂ F ≤ LinearMap.ker Φ := by
    rw [equationSpace_complexify]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (hc x (hall x hx))
  obtain ⟨x,hx,hn⟩ := h
  exact hn (LinearMap.mem_ker.mp (hk hx))

end Q484.Stopping
