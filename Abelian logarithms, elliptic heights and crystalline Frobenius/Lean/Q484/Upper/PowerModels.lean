import Q484.Upper.Models
import Q484.Upper.PowerApprox
import Q484.Spectral.PowerTraceError

namespace Q484.Upper
open Q484.Criterion Q484.Spectral
open scoped Classical

theorem pairedPowerModels {K G ι : Type} [Field K] [NumberField K] [Fintype ι]
    (f : G → (K →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : K) (hi : ∀ g, f g i = Complex.I) (s : Finset G)
    (A : ι → K) (Z : G → ι → ℂ) (t : ℕ) (M P : ℝ) (hp : 0 ≤ P)
    (ht : ∀ σ : K →ₐ[ℚ] ℂ, arrayNorm (fun j => σ (A j)) + 1 ≤ M)
    (he : ∀ g ∈ s, arrayNorm ((fun j => f g (A j)) - Z g) ≤ (2 : ℝ) ^ (-P)) :
    ∃ models : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Fin t → ι),
      (∀ g ∈ s, models (f g) = powerVector (Z g) t) ∧
      (∀ g ∈ s, models (conjEmbedding (f g)) = conjugateModel (powerVector (Z g) t)) ∧
      (∀ σ ∈ paired f s, ‖embeddedArray (powerArray A t) σ - models σ‖ ≤
        (t : ℝ) * M ^ (t - 1) * (2 : ℝ) ^ (-P)) ∧
      (∀ σ ∉ paired f s, models σ = 0 ∧ ‖embeddedArray (powerArray A t) σ‖ ≤ M ^ t) := by
  have bound (g : G) (hg : g ∈ s) :
      ‖embeddedArray (powerArray A t) (f g) - powerVector (Z g) t‖ ≤
        (t : ℝ) * M ^ (t - 1) * (2 : ℝ) ^ (-P) := by
    rw [embeddedPower A t (f g)]
    exact powerVector_error _ _ t M P hp (ht (f g)) (he g hg)
  obtain ⟨models, hbase, hconj, hin, hout⟩ :=
    pairedModels f hf i hi s (powerArray A t) (fun g => powerVector (Z g) t) _ bound
  refine ⟨models, hbase, hconj, hin, ?_⟩
  intro σ hσ
  refine ⟨hout σ hσ, ?_⟩
  rw [embeddedPower A t σ]
  change ‖tracePower (fun j => σ (A j)) t‖ ≤ M ^ t
  rw [tracePower_norm]
  exact pow_le_pow_left₀ (arrayNorm_nonneg _) (by linarith [ht σ]) _

end Q484.Upper
