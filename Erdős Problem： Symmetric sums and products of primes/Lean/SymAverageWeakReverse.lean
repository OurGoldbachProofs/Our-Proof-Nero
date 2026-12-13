import Mathlib
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem simple_symm (U : H ≃ₗᵢ[ℂ] H)
    (simple : ∀ c : ℂ, ∀ f g : H, U f = c • f → U g = c • g → f ≠ 0 → ∃ d : ℂ, g = d • f) :
    ∀ c : ℂ, ∀ f g : H, U.symm f = c • f → U.symm g = c • g → f ≠ 0 → ∃ d : ℂ, g = d • f := by
  intro c f g hf hg ne
  have hc : c ≠ 0 := by
    rintro rfl
    apply ne
    apply U.symm.injective
    simp [hf]
  have rev (x : H) (h : U.symm x = c • x) : U x = c⁻¹ • x := by
    have e : x = c • U x := by
      simpa only [U.apply_symm_apply, map_smul] using congrArg U h
    calc
      U x = c⁻¹ • (c • U x) := (inv_smul_smul₀ hc (U x)).symm
      _ = c⁻¹ • x := congrArg (fun y : H => c⁻¹ • y) e.symm
  exact simple c⁻¹ f g (rev f hf) (rev g hg) ne
#print axioms simple_symm
end Sym.Average
