import Q484.ExtensionsFull.Paired

namespace Q484.OnePlaceFull
open Q484.Criterion Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

noncomputable def paired (S : Finset (K →ₐ[ℚ] ℂ)) :=
  S ∪ S.image conjEmbedding

theorem mem_paired (S : Finset (K →ₐ[ℚ] ℂ)) (σ : K →ₐ[ℚ] ℂ) :
    σ ∈ paired S ↔ σ ∈ S ∨ conjEmbedding σ ∈ S := by
  simp only [paired, Finset.mem_union, Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    simpa only [conjEmbedding_twice] using hτ
  · exact fun hσ => ⟨conjEmbedding σ,hσ,conjEmbedding_twice σ⟩

theorem paired_conj (S : Finset (K →ₐ[ℚ] ℂ)) (σ : K →ₐ[ℚ] ℂ)
    (h : σ ∈ paired S) : conjEmbedding σ ∈ paired S := by
  rw [mem_paired, conjEmbedding_twice]
  exact ((mem_paired S σ).mp h).symm

theorem paired_card (S : Finset (K →ₐ[ℚ] ℂ))
    (hs : ∀ σ ∈ S, conjEmbedding σ ∉ S) :
    (paired S).card = 2 * S.card := by
  have dis : Disjoint S (S.image conjEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro σ hσ he
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp he
    exact hs τ hτ hσ
  rw [paired, Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (conjEmbedding_involutive K).injective, two_mul]

theorem paired_weight (S : Finset (K →ₐ[ℚ] ℂ))
    (hs : ∀ σ ∈ S, conjEmbedding σ ∉ S) {threshold : ℝ}
    (h : threshold * (finrank ℚ K : ℝ) ≤ 2 * (S.card : ℝ)) :
    threshold * (finrank ℚ K : ℝ) ≤ ((paired S).card : ℝ) := by
  rw [paired_card S hs, Nat.cast_mul, Nat.cast_ofNat]
  exact h

noncomputable def fixedSet (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] [Algebra F ℂ] :=
  Finset.univ.image (fun φ : K →ₐ[F] ℂ => φ.restrictScalars ℚ)

variable {F : Type} [Field F] [NumberField F] [Algebra F K]
  [FiniteDimensional F K] [Algebra F ℂ]

theorem fixed_weight (x : F)
    (hx : star (algebraMap F ℂ x) ≠ algebraMap F ℂ x) {threshold : ℝ}
    (h : threshold * (finrank ℚ F : ℝ) ≤ 2) :
    (∀ σ ∈ fixedSet F K, conjEmbedding σ ∉ fixedSet F K) ∧
      threshold * (finrank ℚ K : ℝ) ≤ 2 * ((fixedSet F K).card : ℝ) :=
  Q484.ExtensionsFull.fixedRepresentatives (K := K) x hx h

theorem fixed_paired_weight (x : F)
    (hx : star (algebraMap F ℂ x) ≠ algebraMap F ℂ x) {threshold : ℝ}
    (h : threshold * (finrank ℚ F : ℝ) ≤ 2) :
    threshold * (finrank ℚ K : ℝ) ≤ ((paired (fixedSet F K)).card : ℝ) := by
  obtain ⟨hs, hw⟩ := fixed_weight (K := K) x hx h
  exact paired_weight _ hs hw

end Q484.OnePlaceFull
