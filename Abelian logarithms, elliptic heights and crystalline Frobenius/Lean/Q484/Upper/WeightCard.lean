import Q484.Upper.Paired
import Q484.Quant.Galois

namespace Q484.Upper

open Q484.Quant Finset
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsScalarTower ℚ F K]

/-- Each exceptional automorphism supplies both embeddings. They are
distinct and omit the distinguished embedding, so the field degree itself
bounds the number of signed summands. -/
theorem weightCard_lt (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (bad : Finset (K ≃ₐ[F] K)) (he : 1 ∉ bad) :
    Fintype.card (↥bad × Bool) < Module.finrank ℚ K := by
  let f := orbitEmbedding (F := F) τ
  obtain ⟨hc, h₀, _⟩ := paired_card f (orbitEmbedding_injective τ) _
    (orbitEmbedding_i τ i hi) bad 1 he
  have hd := Finset.card_le_univ (insert (f 1) (paired f bad))
  rw [Finset.card_insert_of_notMem h₀, hc, AlgHom.card] at hd
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm]
  exact hd

theorem weightCard (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (bad : Finset (K ≃ₐ[F] K)) (he : 1 ∉ bad) {N : ℕ}
    (hK : Module.finrank ℚ K ≤ 2 ^ N) :
    Fintype.card (↥bad × Bool) ≤ 2 ^ N :=
  (weightCard_lt τ i hi bad he).le.trans hK

/-- Empty exceptional sets require no spectral data. In the remaining
case both index conditions for SumOrbitData are supplied to the proof. -/
theorem weightCard_upper [Fintype (K ≃ₐ[F] K)]
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (bad : Finset (K ≃ₐ[F] K)) (he : 1 ∉ bad) {N : ℕ}
    (hK : Module.finrank ℚ K ≤ 2 ^ N) {threshold : ℝ} (ht : 0 ≤ threshold)
    (step : ∀ [Nonempty (↥bad × Bool)], Fintype.card (↥bad × Bool) ≤ 2 ^ N →
      (bad.card : ℝ) / (univ : Finset (K ≃ₐ[F] K)).card ≤
        (Module.finrank ℚ F : ℝ) * threshold) :
    (bad.card : ℝ) / (univ : Finset (K ≃ₐ[F] K)).card ≤
      (Module.finrank ℚ F : ℝ) * threshold := by
  rcases bad.eq_empty_or_nonempty with h | ⟨g, hg⟩
  · rw [h, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) ht
  · letI : Nonempty (↥bad × Bool) := ⟨(⟨g, hg⟩, false)⟩
    exact step (weightCard τ i hi bad he hK)

end Q484.Upper
