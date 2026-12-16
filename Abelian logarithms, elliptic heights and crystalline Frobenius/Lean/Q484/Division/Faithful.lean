import Mathlib

namespace Q484.Division

variable {K L Ω β : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Normal K Ω] [Finite β]

/-- Lift each automorphism of the finite division field to the normal ambient
field. Its code determines its restriction, independently of the chosen lift. -/
theorem finrank_le_card_of_encoder [Algebra L Ω] [IsScalarTower K L Ω]
    [FiniteDimensional K L] [IsGalois K L]
    (f : (Ω ≃ₐ[K] Ω) → β)
    (hf : ∀ σ τ, f σ = f τ → ∀ x : L,
      (τ⁻¹ * σ) (algebraMap L Ω x) = algebraMap L Ω x) :
    Module.finrank K L ≤ Nat.card β := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  refine Nat.card_le_card_of_injective (fun σ : L ≃ₐ[K] L => f (σ.liftNormal Ω)) ?_
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  have he := hf (σ.liftNormal Ω) (τ.liftNormal Ω) h x
  change (τ.liftNormal Ω).symm ((σ.liftNormal Ω) (algebraMap L Ω x)) =
    algebraMap L Ω x at he
  have he' := congrArg (τ.liftNormal Ω) he
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.liftNormal_commutes,
    AlgEquiv.liftNormal_commutes] at he'
  exact (algebraMap L Ω).injective he'

/-- Subgroup form for any finite Galois subextension fixed by the kernel. -/
theorem finrank_le_card_of_fixedField_encoder
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (hE : E ≤ IntermediateField.fixedField H)
    (f : (Ω ≃ₐ[K] Ω) → β) (hf : ∀ σ τ, f σ = f τ → τ⁻¹ * σ ∈ H) :
    Module.finrank K E ≤ Nat.card β := by
  apply finrank_le_card_of_encoder (L := E) f
  intro σ τ h x
  exact (IntermediateField.mem_fixedField_iff H (x : Ω)).mp (hE x.property)
    _ (hf σ τ h)

end Q484.Division
