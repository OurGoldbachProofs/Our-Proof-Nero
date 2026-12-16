import Mathlib

namespace Q484.Quant

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsScalarTower ℚ F K]

noncomputable def orbitEmbedding (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) : K →ₐ[ℚ] ℂ :=
  τ.comp (g.toAlgHom.restrictScalars ℚ)

theorem orbitEmbedding_injective (τ : K →ₐ[ℚ] ℂ) :
    Function.Injective (orbitEmbedding (F := F) τ) := by
  intro g h e
  ext x
  apply τ.injective
  exact DFunLike.congr_fun e x

theorem orbitEmbedding_i (τ : K →ₐ[ℚ] ℂ) (i : F)
    (hi : τ (algebraMap F K i) = Complex.I) (g : K ≃ₐ[F] K) :
    orbitEmbedding τ g (algebraMap F K i) = Complex.I := by
  change τ (g (algebraMap F K i)) = _
  rw [g.commutes, hi]

theorem orbit_degree (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] :
    (Module.finrank ℚ K : ℝ) =
      (Module.finrank ℚ F : ℝ) * (Fintype.card (K ≃ₐ[F] K) : ℝ) := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul]

end Q484.Quant
