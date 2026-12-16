import Q484.Quant.Galois
import Q484.ExtensionsFull.Representatives

namespace Q484.CompareFull
open Q484.Quant Q484.Criterion Q484.ExtensionsFull
open scoped Classical

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsScalarTower ℚ F K]

/-- The entire orbit agrees on the marked scalar. Its conjugate orbit
has the opposite imaginary part there. -/
theorem galoisReps (σ₀ : K →ₐ[ℚ] ℂ) (i : F)
    (hi : (σ₀ (algebraMap F K i)).im ≠ 0)
    (bad : Finset (K ≃ₐ[F] K)) (h1 : 1 ∉ bad) :
    let reps := bad.image (orbitEmbedding σ₀)
    reps.card = bad.card ∧ (∀ σ ∈ reps, conjEmbedding σ ∉ reps) ∧
      ¬represented reps σ₀ ∧ conjEmbedding σ₀ ≠ σ₀ := by
  intro reps
  have agree (σ : K →ₐ[ℚ] ℂ) (hσ : σ ∈ reps) :
      σ (algebraMap F K i) = σ₀ (algebraMap F K i) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hσ
    change σ₀ (γ (algebraMap F K i)) = _
    rw [γ.commutes]
  have sep (σ : K →ₐ[ℚ] ℂ) (hs : σ (algebraMap F K i) = σ₀ (algebraMap F K i))
      (he : conjEmbedding σ (algebraMap F K i) = σ₀ (algebraMap F K i)) : False := by
    have him := congrArg Complex.im he
    change -(σ (algebraMap F K i)).im = (σ₀ (algebraMap F K i)).im at him
    rw [hs] at him
    exact hi (by linarith)
  refine ⟨Finset.card_image_of_injective _ (orbitEmbedding_injective σ₀),
    fun σ hσ hc => sep σ (agree σ hσ) (agree _ hc), ?_,
    fun h => sep σ₀ rfl (DFunLike.congr_fun h _)⟩
  rintro (h | h)
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
    have eg : γ = 1 := by
      ext x
      apply σ₀.injective
      exact DFunLike.congr_fun he x
    exact h1 (eg ▸ hγ)
  · exact sep σ₀ rfl (agree _ h)

end Q484.CompareFull
