import Q484.Readout.Imaginary
import Q484.Readout.ComplexLift
import Q484.Quant.Galois

namespace Q484.Readout
open Q484.Quant
noncomputable section

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω]

def levelEmbedding (τ : Ω →ₐ[ℚ] ℂ) (L : IntermediateField K Ω) : L →ₐ[ℚ] ℂ :=
  τ.comp (IsScalarTower.toAlgHom ℚ L Ω)

theorem levelEmbedding_apply (τ : Ω →ₐ[ℚ] ℂ) (L : IntermediateField K Ω) (x : L) :
    levelEmbedding τ L x = τ x := rfl

theorem levelEmbedding_compatible (τ : Ω →ₐ[ℚ] ℂ)
    {L M : IntermediateField K Ω} (h : L ≤ M) (x : L) :
    levelEmbedding τ M (IntermediateField.inclusion h x) = levelEmbedding τ L x := rfl

theorem levelEmbedding_orbit (τ : Ω →ₐ[ℚ] ℂ) (L : IntermediateField K Ω)
    [NumberField L] (g : L ≃ₐ[K] L) (x : L) :
    orbitEmbedding (levelEmbedding τ L) g x = τ (g x) := rfl

theorem levelEmbedding_family [IsAlgClosure K Ω] (σ : K →ₐ[ℚ] ℂ)
    (hi : ∃ i : K, i^2 = -1) :
    ∃ (τ : Ω →ₐ[ℚ] ℂ) (i : K), i^2 = -1 ∧ σ i = Complex.I ∧
      (∀ x : K, τ (algebraMap K Ω x) = σ x) ∧
      ∀ L : IntermediateField K Ω,
        (∀ x : K, levelEmbedding τ L (algebraMap K L x) = σ x) ∧
        levelEmbedding τ L (algebraMap K L i) = Complex.I ∧
        ∀ [NumberField L] (g : L ≃ₐ[K] L),
          orbitEmbedding (levelEmbedding τ L) g (algebraMap K L i) = Complex.I := by
  obtain ⟨τ, hτ⟩ := complexLift Ω σ
  obtain ⟨i, hi, hσ⟩ := choose_imaginary σ hi
  refine ⟨τ, i, hi, hσ, hτ, fun L => ⟨fun x => hτ x, (hτ i).trans hσ, ?_⟩⟩
  intro _ g
  rw [levelEmbedding_orbit, g.commutes]
  exact (hτ i).trans hσ

end
end Q484.Readout
