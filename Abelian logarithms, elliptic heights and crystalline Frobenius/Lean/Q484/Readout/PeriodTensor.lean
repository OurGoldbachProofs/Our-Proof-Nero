import Q484.Readout.PeriodBasis

namespace Q484.Readout
open scoped TensorProduct

variable {Idx V C : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

/-- Transport the integral period basis along the complex comparison. -/
theorem period_tensor (exp : V →+ C) (b : Module.Basis Idx ℤ exp.ker)
    (h : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (hh : ∀ x : exp.ker, h (1 ⊗ₜ[ℤ] x) = (x : V)) :
    LinearIndependent ℂ (fun i => (b i : V)) ∧
      Submodule.span ℂ (Set.range fun i => (b i : V)) = ⊤ := by
  let B := (b.baseChange ℂ).map h
  have he : (fun i => (b i : V)) = ⇑B := by
    funext i
    simp only [B, Module.Basis.map_apply, Module.Basis.baseChange_apply, hh]
  rw [he]
  exact ⟨B.linearIndependent, B.span_eq⟩

theorem period_basis_tensor [Fintype Idx] (exp : V →+ C) (b : Module.Basis Idx ℤ exp.ker)
    (h : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (hh : ∀ x : exp.ker, h (1 ⊗ₜ[ℤ] x) = (x : V)) :
    ∃ e : (Idx → ℂ) ≃ₗ[ℂ] V, ∀ z : Idx → ℂ,
      exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a := by
  obtain ⟨hi, hs⟩ := period_tensor exp b h hh
  exact period_basis exp b hi hs

end Q484.Readout
